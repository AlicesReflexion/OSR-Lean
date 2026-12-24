module

public import OSR.Rubi.C6.S6_7_8.Stated
public import OSR.Rubi.C6.S6_7_8.Proofs2
public import OSR.Rubi.C6.S6_7_8.Proofs6
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: `tanh^p` and `coth^p` in terms of powers of `x`, for every `p`

With `Z = e^(2 d (a + b ln x))`, `tanh = (-1 + Z) / (1 + Z)` and `coth = (-1 - Z) / (1 - Z)`.  The numbers
`-1 + z` and `1 + z` have the same imaginary part, so their arguments differ by less than `π` where
`-1 + z` is not on the branch cut: the power of the quotient is the quotient of the powers, and no
locally constant factor is needed. -/

namespace OSR.Rubi.S6_7_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The arguments of `-1 + z` and `1 + z` differ by less than `π`. -/
theorem quotient_cpow {z : ℂ} (h : -1 + z ∈ Complex.slitPlane) :
    1 + z ∈ Complex.slitPlane ∧ (-1 + z) * (1 + z)⁻¹ ∈ Complex.slitPlane ∧
      ∀ p : ℂ, ((-1 + z) * (1 + z)⁻¹) ^ p = (-1 + z) ^ p * ((1 + z) ^ p)⁻¹ := by
  have h1 : 1 + z ∈ Complex.slitPlane := by
    rcases h with h | h
    · exact .inl (by simp at h ⊢; linarith)
    · exact .inr (by simpa using h)
  have h0 := Complex.slitPlane_ne_zero h
  have h2 := Complex.slitPlane_ne_zero h1
  have hw := Complex.slitPlane_arg_ne_pi h1
  have ha : (-1 + z).arg + ((1 + z)⁻¹).arg ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [Complex.arg_inv, ite_eq_right hw]
    have a1 := Complex.neg_pi_lt_arg (-1 + z)
    have a2 := lt_of_le_of_ne (Complex.arg_le_pi (-1 + z)) (Complex.slitPlane_arg_ne_pi h)
    have b1 := Complex.neg_pi_lt_arg (1 + z)
    have b2 := lt_of_le_of_ne (Complex.arg_le_pi (1 + z)) hw
    have him : (-1 + z).im = (1 + z).im := by simp
    rcases lt_trichotomy (1 + z).im 0 with hi | hi | hi
    · have c1 := Complex.arg_neg_iff.2 hi
      have c2 := Complex.arg_neg_iff.2 (him ▸ hi)
      constructor <;> linarith
    · have c1 : (1 + z).arg = 0 := Complex.arg_eq_zero_iff.2
        ⟨(h1.resolve_right (not_not.2 hi)).le, hi⟩
      constructor <;> linarith
    · have c1 := Complex.arg_nonneg_iff.2 hi.le
      have c2 := Complex.arg_nonneg_iff.2 (him ▸ hi.le)
      constructor <;> linarith
  refine ⟨h1, ?_, fun p => ?_⟩
  · rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, mul_ne_zero h0 (inv_ne_zero h2)⟩
    rw [Complex.arg_mul h0 (inv_ne_zero h2) ⟨ha.1, ha.2.le⟩]
    exact ha.2.ne
  · rw [Complex.mul_cpow ⟨ha.1, ha.2.le⟩, Complex.inv_cpow _ _ hw]

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem square_eq (fc : FunCalc I) {v : 𝕜} (h : HasPowers I P v) (a b d : 𝕜) :
    I.exp (2 * a * d) * P.pow v (2 * b * d) = I.exp (d * (a + b * I.ln v)) ^ 2 := by
  rw [(h.2 _).2, ← fc.exp_add, ← exp_two fc]
  congr 1
  ring

theorem square_varies {E : Ext ℂ} {f : ℂ → ℂ} {ε a b d t : ℂ} (hε : ε ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (ht : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane)
    (h : ∀ v ∈ Complex.slitPlane, f v = -1 + ε * (Interp.complex.withExt E).exp
      (d * (a + b * (Interp.complex.withExt E).ln v)) ^ 2) : Varies t f :=
  ⟨_, nhdsWithin_le_nhds <| (eventually_eventually_nhds.2 ht).mono fun v hv =>
    have h0 := Complex.slitPlane_ne_zero hv.self_of_nhds
    have h1 := ((FunCalc.complexWith E).exp _).comp v
      ((((Complex.hasDerivAt_log hv.self_of_nhds).const_mul b).const_add a).const_mul d)
    ⟨((((h1.fun_pow 2).const_mul ε).const_add (-1))).congr_of_eventuallyEq (hv.mono h), by
      simpa [hε, hb, hd] using ⟨Complex.exp_ne_zero _, h0⟩⟩⟩

/-- The integrals of two functions with the same values. -/
theorem same_integrand {cs : List Cond} {F G : Expr}
    (h : ∀ (env : String → 𝕜) (v : 𝕜), DefinedF I P (Function.update env "x" v) F →
      DefinedF I P (Function.update env "x" v) G ∧
        evalF I P (Function.update env "x" v) G = evalF I P (Function.update env "x" v) F) :
    AntiderivRecHoldsF I P "x" cs F (.var "I1") [("I1", G)] := by
  intro env _ t hF
  have h1 := hF.mono fun v hv => (h env v hv).1
  simp only [List.mem_singleton, forall_eq]
  refine ⟨h1, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  rw [← (h env t hF.self_of_nhds).2]
  simpa [evalF, recEnv] using hΦ

/-- The integrals of two functions with the same values off the cuts `es`. -/
theorem same_integrand_off_cut {E : Ext ℂ} {cs : List Cond} {F G : Expr} {es : List Expr}
    (h : ∀ (env : String → ℂ) (v : ℂ),
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) F →
      (∀ e ∈ es, evalF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e ∈
        Complex.slitPlane) →
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) G ∧
        evalF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) G =
          evalF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) F) :
    AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs (cutAway F es) (.var "I1")
      [("I1", G)] :=
  same_integrand fun env v hv => by
    obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 hv
    rw [evalF_cutAway]
    exact h env v h1 fun e he => (h2 e he).2

theorem tanh_quotient (fc : FunCalc I) (u : 𝕜) (h : 1 + 1 * I.exp u ^ 2 ≠ 0) : I.fn .cosh u ≠ 0 ∧
    I.fn .tanh u = (-1 + 1 * I.exp u ^ 2) * (1 + 1 * I.exp u ^ 2)⁻¹ := by
  have hE := fc.exp_ne u
  have hc : I.fn .cosh u = (1 + 1 * I.exp u ^ 2) * ((I.exp u)⁻¹ * 2⁻¹) := by rw [fc.cosh_exp]; field_simp; ring
  refine ⟨by rw [hc]; exact mul_ne_zero h (mul_ne_zero (inv_ne_zero hE) (by norm_num)), ?_⟩
  rw [fc.tanh_eq, hc, fc.sinh_exp]
  field_simp
  ring

theorem coth_quotient (fc : FunCalc I) (u : 𝕜) (h : 1 + (-1) * I.exp u ^ 2 ≠ 0) : I.fn .sinh u ≠ 0 ∧
    I.fn .coth u = (-1 + (-1) * I.exp u ^ 2) * (1 + (-1) * I.exp u ^ 2)⁻¹ := by
  have hE := fc.exp_ne u
  have hc : I.fn .sinh u = (1 + (-1) * I.exp u ^ 2) * (-(I.exp u)⁻¹ * 2⁻¹) := by rw [fc.sinh_exp]; field_simp; ring
  refine ⟨by rw [hc]; exact mul_ne_zero h (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hE)) (by norm_num)), ?_⟩
  rw [fc.coth_eq, hc, fc.cosh_exp]
  field_simp
  ring

theorem rule31_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule31.conditions rule31.body rule31.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule31, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, square_varies (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← square_eq fc hv]
    simp [evalF]

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex := by
  refine ⟨by simp [Supported, rule31.heads], fun E _ => ⟨rule31_cut E, ?_⟩⟩
  refine same_integrand_off_cut fun env v h1 h2 => ?_
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v :=
    .complex (by simpa [evalF] using h2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have he := square_eq fc hv (env "a") (env "b") (env "d")
  have h3 : -1 + 1 * (Interp.complex.withExt E).exp (env "d" * (env "a" + env "b" *
      (Interp.complex.withExt E).ln v)) ^ 2 ∈ Complex.slitPlane := by
    rw [← he]; simpa [evalF] using h2 _ List.mem_cons_self
  obtain ⟨h4, h5, h6⟩ := quotient_cpow h3
  have h7 := tanh_quotient fc _ (Complex.slitPlane_ne_zero h4)
  simp [rule31, DefinedF, evalF, K.pow_neg_one, he, h7.2] at h1 ⊢
  simp only [one_mul] at h3 h4 h6
  have d3 : (PowerExt.complexWith E).powDefined _ (env "p") := .inl h3
  have d4 : (PowerExt.complexWith E).powDefined _ (env "p") := .inl h4
  have h8 := (PowerAlg.complexWith E).ne_zero _ _ d4
  exact ⟨⟨⟨(hv.2 _).1, d3⟩, ⟨(hv.2 _).1, d4⟩, .inl h8⟩, (h6 _).symm⟩

theorem rule32_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule32.conditions rule32.body rule32.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule32, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, square_varies (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← square_eq fc hv]
    simp [evalF]

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex := by
  refine ⟨by simp [Supported, rule32.heads], fun E _ => ⟨rule32_cut E, ?_⟩⟩
  refine same_integrand_off_cut fun env v h1 h2 => ?_
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v :=
    .complex (by simpa [evalF] using h2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have he := square_eq fc hv (env "a") (env "b") (env "d")
  have h3 : -1 + (-1) * (Interp.complex.withExt E).exp (env "d" * (env "a" + env "b" *
      (Interp.complex.withExt E).ln v)) ^ 2 ∈ Complex.slitPlane := by
    rw [← he]; simpa [evalF] using h2 _ List.mem_cons_self
  obtain ⟨h4, h5, h6⟩ := quotient_cpow h3
  have h7 := coth_quotient fc _ (Complex.slitPlane_ne_zero h4)
  simp [rule32, DefinedF, evalF, K.pow_neg_one, he, h7.2] at h1 ⊢
  simp only [neg_one_mul] at h3 h4 h6
  have d3 : (PowerExt.complexWith E).powDefined _ (env "p") := .inl h3
  have d4 : (PowerExt.complexWith E).powDefined _ (env "p") := .inl h4
  have h8 := (PowerAlg.complexWith E).ne_zero _ _ d4
  exact ⟨⟨⟨(hv.2 _).1, d3⟩, ⟨(hv.2 _).1, d4⟩, .inl h8⟩, (h6 _).symm⟩

theorem rule35_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule35.conditions rule35.body rule35.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule35, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, square_varies (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← square_eq fc hv]
    simp [evalF]

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex := by
  refine ⟨by simp [Supported, rule35.heads], fun E _ => ⟨rule35_cut E, ?_⟩⟩
  refine same_integrand_off_cut fun env v h1 h2 => ?_
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v :=
    .complex (by simpa [evalF] using h2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have he := square_eq fc hv (env "a") (env "b") (env "d")
  have h3 : -1 + 1 * (Interp.complex.withExt E).exp (env "d" * (env "a" + env "b" *
      (Interp.complex.withExt E).ln v)) ^ 2 ∈ Complex.slitPlane := by
    rw [← he]; simpa [evalF] using h2 _ List.mem_cons_self
  obtain ⟨h4, h5, h6⟩ := quotient_cpow h3
  have h7 := tanh_quotient fc _ (Complex.slitPlane_ne_zero h4)
  simp [rule35, DefinedF, evalF, K.pow_neg_one, he, h7.2] at h1 ⊢
  simp only [one_mul] at h3 h4 h6
  have d3 : (PowerExt.complexWith E).powDefined _ (env "p") := .inl h3
  have d4 : (PowerExt.complexWith E).powDefined _ (env "p") := .inl h4
  have h8 := (PowerAlg.complexWith E).ne_zero _ _ d4
  exact ⟨⟨⟨h1.1, (hv.2 _).1, d3⟩, ⟨(hv.2 _).1, d4⟩, .inl h8⟩, (mul_assoc _ _ _).trans (congrArg _ (h6 _).symm)⟩

theorem rule36_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule36.conditions rule36.body rule36.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule36, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, square_varies (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← square_eq fc hv]
    simp [evalF]

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex := by
  refine ⟨by simp [Supported, rule36.heads], fun E _ => ⟨rule36_cut E, ?_⟩⟩
  refine same_integrand_off_cut fun env v h1 h2 => ?_
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v :=
    .complex (by simpa [evalF] using h2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have he := square_eq fc hv (env "a") (env "b") (env "d")
  have h3 : -1 + (-1) * (Interp.complex.withExt E).exp (env "d" * (env "a" + env "b" *
      (Interp.complex.withExt E).ln v)) ^ 2 ∈ Complex.slitPlane := by
    rw [← he]; simpa [evalF] using h2 _ List.mem_cons_self
  obtain ⟨h4, h5, h6⟩ := quotient_cpow h3
  have h7 := coth_quotient fc _ (Complex.slitPlane_ne_zero h4)
  simp [rule36, DefinedF, evalF, K.pow_neg_one, he, h7.2] at h1 ⊢
  simp only [neg_one_mul] at h3 h4 h6
  have d3 : (PowerExt.complexWith E).powDefined _ (env "p") := .inl h3
  have d4 : (PowerExt.complexWith E).powDefined _ (env "p") := .inl h4
  have h8 := (PowerAlg.complexWith E).ne_zero _ _ d4
  exact ⟨⟨⟨h1.1, (hv.2 _).1, d3⟩, ⟨(hv.2 _).1, d4⟩, .inl h8⟩, (mul_assoc _ _ _).trans (congrArg _ (h6 _).symm)⟩

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ => rule31_linear (LnLaws.realWith E)⟩

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_linear (LnLaws.realWith E)⟩

end

end OSR.Rubi.S6_7_8
