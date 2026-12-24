module

public import OSR.Rubi.C2.S2_3.Stated12
public import OSR.Rubi.C2.S2_3.Stated7
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: substitutions by a root or an exponential function

Each rule is proved once for `y = (c + d x) ^ (1/k)` or `y = e ^ L`, where `y ^ (k p) = (c + d x) ^ p` or
`y ^ p = e ^ (L p)` for the exponents `p` in the rule. Over ℝ that is always so. -/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {cs : List Cond}

/-- RUBI 2.3 #92 -/
theorem rule22_at (K : PowerCalc I P) (A : PowerAlg I P)
    (hc : ∀ c ∈ rule22.conditions, c ∈ cs)
    (hroot : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ u p, P.powDefined u (env "n") →
      P.powDefined u p → P.powDefined u (I.ext.fn "k" [env "n"])⁻¹ ∧
        P.powDefined (P.pow u (I.ext.fn "k" [env "n"])⁻¹) (I.ext.fn "k" [env "n"] * p) ∧
        P.pow (P.pow u (I.ext.fn "k" [env "n"])⁻¹) (I.ext.fn "k" [env "n"] * p) = P.pow u p) :
    AntiderivSubstHoldsF I P "x" cs rule22.body rule22.result rule22.integrals rule22.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  have hroot := hroot env hcs
  replace hcs := fun c h => hcs c (hc c h)
  simp [rule22, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, -eventually_and,
    -mul_inv_rev] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "F" = F, env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨hkd, hk⟩, -, hd⟩ := hcs
  have h0 := hF.self_of_nhds
  have hu := K.ne_zero _ _ h0.1
  have hr := (hroot _ m h0.2.1 h0.1).1
  have hy := A.ne_zero _ _ hr
  have key : ∀ v, P.powDefined (c + d * v) m → P.powDefined (c + d * v) n →
      P.powDefined (P.pow (c + d * v) k⁻¹) (k * (m + 1) + -1) ∧
        P.pow (P.pow (c + d * v) k⁻¹) (k * (m + 1) + -1) =
          P.pow (c + d * v) m * (c + d * v) * (P.pow (c + d * v) k⁻¹)⁻¹ := fun v h1 h2 => by
    have h3 := hroot _ (m + 1) h2 (K.defined_add_one h1)
    have h4 := A.ne_zero _ _ h3.1
    have h5 := K.pow_add_int _ (k * (m + 1)) (-1) h4
    push_cast at h5
    refine ⟨by simpa using K.shift_defined _ _ (-1) h3.2.1, ?_⟩
    rw [h5, h3.2.2, K.pow_add_one m (K.ne_zero _ _ h1), zpow_neg_one]
  refine ⟨fun _ => k * d⁻¹, _, _, strict_pow K (hasStrictDerivAt_affine c d t) hr, ?_,
    hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · simp [hk, hd, hu, hy]
  · rw [(key t h0.1 h0.2.1).2, (hroot _ n h0.2.1 h0.2.1).2.2]
    generalize P.pow (c + d * t) k⁻¹ = y at *
    field_simp
  · have h3 := hroot _ n h.2.1 h.2.1
    simp [key v h.1 h.2.1, h3.1, h3.2, h.2.2, hkd, hk, hd]

theorem exp_pow_real (E : Ext ℝ) (L p : ℝ) :
    (PowerExt.realWith E).powDefined ((Interp.real.withExt E).exp L) p ∧
      (PowerExt.realWith E).pow ((Interp.real.withExt E).exp L) p = (Interp.real.withExt E).exp (L * p) :=
  ⟨.inl (Real.exp_pos L), (Real.exp_mul L p).symm⟩

theorem exp_pow_complex (E : Ext ℂ) (L : ℂ) {p : ℂ} {j : ℤ} (h : p = j) :
    (PowerExt.complexWith E).powDefined ((Interp.complex.withExt E).exp L) p ∧
      (PowerExt.complexWith E).pow ((Interp.complex.withExt E).exp L) p =
        (Interp.complex.withExt E).exp (L * p) :=
  ⟨.inr ⟨Complex.exp_ne_zero L, j, h⟩, by
    change Complex.exp L ^ p = Complex.exp (L * p)
    rw [h, Complex.cpow_intCast, ← Complex.exp_int_mul, mul_comm]⟩

/-- The value of `y ^ (s q - 1)` and `y ^ s` for `y = e ^ L`. -/
theorem exp_pow (K : PowerCalc I P) (C : FunCalc I) {L p : 𝕜}
    (h : P.powDefined (I.exp L) p ∧ P.pow (I.exp L) p = I.exp (L * p)) :
    P.powDefined (I.exp L) (p + -1) ∧ P.pow (I.exp L) (p + -1) = I.exp (L * p) * (I.exp L)⁻¹ := by
  have h5 := K.pow_add_int _ p (-1) (C.exp_ne L)
  push_cast at h5
  exact ⟨by simpa using K.shift_defined _ _ (-1) h.1, by rw [h5, h.2, zpow_neg_one]⟩

/-- RUBI 2.3 #95 -/
theorem rule55_at (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    (hc : ∀ c ∈ rule55.conditions, c ∈ cs)
    (hexp : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ s q L,
      s = I.ext.fn "s" [env "g", env "h", env "G", env "d", env "e", env "F"] →
      q = s * (env "g" * env "h" * I.ln (env "G") * (env "d" * env "e" * I.ln (env "F"))⁻¹) →
      (P.powDefined (I.exp L) s ∧ P.pow (I.exp L) s = I.exp (L * s)) ∧
        P.powDefined (I.exp L) q ∧ P.pow (I.exp L) q = I.exp (L * q)) :
    AntiderivSubstHoldsF I P "x" cs rule55.body rule55.result rule55.integrals rule55.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  have hexp := fun L => hexp env hcs _ _ L rfl rfl
  replace hcs := fun c h => hcs c (hc c h)
  simp [rule55, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, -eventually_and,
    -mul_inv_rev] at hcs hF ⊢
  generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "F" = F,
    env "e" = e, env "c" = c, env "d" = d, env "p" = p at *
  generalize I.ext.fn "s" [g, h, G, d, e, F] = s at *
  obtain ⟨⟨hsd, hs⟩, hd, he, hg, hh, h1⟩ := hcs
  have hX : HasExp I P F := B.of_deriv ((hasStrictDerivAt_affine c d t).const_mul e).hasDerivAt
    (mul_ne_zero he hd) (hF.mono fun v h => h.2.1)
  have hG : HasExp I P G := B.of_deriv ((hasStrictDerivAt_affine f g t).const_mul h).hasDerivAt
    (mul_ne_zero hh hg) (hF.mono fun v h => h.1)
  have hL := B.ln_ne _ hX.1 h1
  have h2 := fun v => hexp (I.ln F * (e * (c + d * v) * s⁻¹))
  have h3 := fun v => exp_pow K C (h2 v).2
  have h4 : ∀ v, I.ln F * (e * (c + d * v) * s⁻¹) * s = I.ln F * (e * (c + d * v)) := fun v => by
    field_simp
  have h5 : ∀ v, P.pow F (e * (c + d * v) * s⁻¹) = I.exp (I.ln F * (e * (c + d * v) * s⁻¹)) :=
    fun v => (hX.2 _).2
  refine ⟨fun _ => s * P.pow G (f * h + -(c * g * h * d⁻¹)) * (d * e * I.ln F)⁻¹, _, _,
    hX.strict C (((hasStrictDerivAt_affine c d t).const_mul e).mul_const s⁻¹), ?_,
    hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · simp [hX.ne_zero C, hL, he, hd, hs]
  · simp only [h5]
    rw [(h3 t).2, (h2 t).1.2, h4, ← (hX.2 (e * (c + d * t))).2, (hG.2 (h * _)).2, (hG.2 (f * h + _)).2]
    have h6 : I.exp (I.ln G * (h * (f + g * t))) = I.exp (I.ln G * (f * h + -(c * g * h * d⁻¹))) *
        I.exp (I.ln F * (e * (c + d * t) * s⁻¹) *
          (s * (g * h * I.ln G * (d * e * I.ln F)⁻¹))) := by
      rw [← C.exp_add]
      congr 1
      field_simp
      ring
    have h7 := C.exp_ne (I.ln F * (e * (c + d * t) * s⁻¹))
    rw [h6]
    generalize I.exp (I.ln F * (e * (c + d * t) * s⁻¹)) = y at *
    generalize I.exp (I.ln F * (e * (c + d * t) * s⁻¹) * (s * (g * h * I.ln G * (d * e * I.ln F)⁻¹))) = z
    generalize P.pow (a + b * P.pow F (e * (c + d * t))) p = w
    field_simp
  · have h6 := h.2.2
    rw [(hX.2 _).2, ← h4, ← (h2 v).1.2, ← h5] at h6
    simp only [← h5] at h2 h3
    simp [-mul_inv_rev, h6, (h2 v).1.1, (h3 v).1, fun p => (hX.2 p).1, fun p => (hG.2 p).1, hX.1, hG.1, hsd, hs, hd, he, hL]

/-- RUBI 2.3 #96 -/
theorem rule56_at (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    (hc : ∀ c ∈ rule56.conditions, c ∈ cs)
    (hexp : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ s q L,
      s = I.ext.fn "s" [env "d", env "e", env "F", env "g", env "h", env "G"] →
      q = s * (env "d" * env "e" * I.ln (env "F") * (env "g" * env "h" * I.ln (env "G"))⁻¹) →
      (P.powDefined (I.exp L) s ∧ P.pow (I.exp L) s = I.exp (L * s)) ∧
        P.powDefined (I.exp L) q ∧ P.pow (I.exp L) q = I.exp (L * q)) :
    AntiderivSubstHoldsF I P "x" cs rule56.body rule56.result rule56.integrals rule56.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  have hexp := fun L => hexp env hcs _ _ L rfl rfl
  replace hcs := fun c h => hcs c (hc c h)
  simp [rule56, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, -eventually_and,
    -mul_inv_rev] at hcs hF ⊢
  generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "F" = F,
    env "e" = e, env "c" = c, env "d" = d, env "p" = p at *
  generalize I.ext.fn "s" [d, e, F, g, h, G] = s at *
  obtain ⟨⟨hsd, hs⟩, hd, he, hg, hh, h1⟩ := hcs
  have hX : HasExp I P F := B.of_deriv ((hasStrictDerivAt_affine c d t).const_mul e).hasDerivAt
    (mul_ne_zero he hd) (hF.mono fun v h => h.2.1)
  have hG : HasExp I P G := B.of_deriv ((hasStrictDerivAt_affine f g t).const_mul h).hasDerivAt
    (mul_ne_zero hh hg) (hF.mono fun v h => h.1)
  have hL := B.ln_ne _ hG.1 h1
  have h2 := fun v => hexp (I.ln G * (h * (f + g * v) * s⁻¹))
  have h3 := fun v => exp_pow K C (h2 v).1
  have h4 : ∀ v, I.ln G * (h * (f + g * v) * s⁻¹) * s = I.ln G * (h * (f + g * v)) := fun v => by
    field_simp
  have h5 : ∀ v, P.pow G (h * (f + g * v) * s⁻¹) = I.exp (I.ln G * (h * (f + g * v) * s⁻¹)) :=
    fun v => (hG.2 _).2
  have h8 : ∀ v, P.pow F (c * e + -(d * e * f * g⁻¹)) * P.pow (P.pow G (h * (f + g * v) * s⁻¹))
      (s * (d * e * I.ln F * (g * h * I.ln G)⁻¹)) = P.pow F (e * (c + d * v)) := fun v => by
    rw [h5, (h2 v).2.2, (hX.2 _).2, (hX.2 _).2, ← C.exp_add]
    congr 1
    field_simp
    ring
  refine ⟨fun _ => s * (g * h * I.ln G)⁻¹, _, _,
    hG.strict C (((hasStrictDerivAt_affine f g t).const_mul h).mul_const s⁻¹), ?_,
    hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · simp [hG.ne_zero C, hL, hh, hg, hs]
  · rw [mul_assoc b, h8]
    simp only [h5]
    rw [(h3 t).2, h4, ← (hG.2 (h * (f + g * t))).2]
    have h7 := C.exp_ne (I.ln G * (h * (f + g * t) * s⁻¹))
    generalize I.exp (I.ln G * (h * (f + g * t) * s⁻¹)) = y at *
    field_simp
  · have h6 := h.2.2
    rw [← h8, ← mul_assoc] at h6
    simp only [← h5] at h2 h3
    simp [-mul_inv_rev, h6, (h2 v).2.1, (h3 v).1, fun p => (hX.2 p).1, fun p => (hG.2 p).1, hX.1, hG.1, hsd, hs, hg, hh, hL]

/-! ## Over ℝ and ℂ -/

/-- If `k` is the denominator of an integer `n`, it is 1. -/
theorem root_cases {k n u p : 𝕜} (K : PowerCalc I P) (hD : ReadsDenominator I)
    (hk : (∀ q : ℚ, ¬(q : 𝕜) = n) ∨ k = I.ext.head ⟨"rubi1", "Denominator"⟩ [n])
    (h1 : P.powDefined u n) (h2 : P.powDefined u p)
    (h : (∀ j : ℤ, n ≠ j) → P.powDefined u k⁻¹ ∧
      P.powDefined (P.pow u k⁻¹) (k * p) ∧ P.pow (P.pow u k⁻¹) (k * p) = P.pow u p) :
    P.powDefined u k⁻¹ ∧
      P.powDefined (P.pow u k⁻¹) (k * p) ∧ P.pow (P.pow u k⁻¹) (k * p) = P.pow u p := by
  by_cases hn : ∃ j : ℤ, n = j
  · obtain ⟨j, rfl⟩ := hn
    obtain rfl : k = 1 := by
      rcases hk with hk | hk
      · exact absurd (by push_cast; rfl) (hk j)
      · rw [hk, (hD [(j : 𝕜)]).1]
        have := Heads.ratValue?_cast (α := 𝕜) (j : ℚ)
        rw [Rat.cast_intCast] at this
        simp [this]
    have h3 := K.int_defined u 1 (K.ne_zero _ _ h1)
    have h4 := K.pow_int u 1
    rw [Int.cast_one] at h3 h4
    rw [zpow_one] at h4
    simpa [h4] using ⟨h3, h2⟩
  · exact h (not_exists.1 hn)

theorem rule22_v2fractional_real : rule22.HoldsFX rule22.heads .real :=
  ⟨by simp [Supported, rule22.heads, Heads.denominator], fun E hE =>
    rule22_at (PowerCalc.realWith E) (PowerAlg.realWith E) (fun _ h => h) fun env hcs u p h1 h2 => by
      have hD : ReadsDenominator (Interp.real.withExt E) :=
        hE Heads.denominator (by simp [rule22.heads]) _ rfl
      simp [rule22, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at hcs
      refine root_cases (PowerCalc.realWith E) hD (hcs.2.1.imp (fun h q e => h q e.symm) (·.2.2)) h1 h2 fun hn => ?_
      have hu : 0 < u := h1.resolve_right fun h => h.2.elim hn
      refine ⟨.inl hu, .inl (Real.rpow_pos_of_pos hu _), ?_⟩
      change (u ^ _) ^ _ = u ^ p
      rw [← Real.rpow_mul hu.le, inv_mul_cancel_left₀ hcs.1.2]⟩

/-- `(u ^ (1/k)) ^ (k p) = u ^ p` over ℂ for a real `k` with `|k| ≥ 1`, off the cut. -/
theorem root_pow_complex {u : ℂ} {k : ℝ} (p : ℂ) (hu : u ∈ Complex.slitPlane) (hk : 1 ≤ |k|) :
    u ^ (k : ℂ)⁻¹ ∈ Complex.slitPlane ∧ (u ^ (k : ℂ)⁻¹) ^ ((k : ℂ) * p) = u ^ p := by
  have h0 := Complex.slitPlane_ne_zero hu
  have hk0 : k ≠ 0 := fun h => by norm_num [h] at hk
  have him : (Complex.log u * (k : ℂ)⁻¹).im = u.arg / k := by
    rw [← Complex.ofReal_inv, Complex.im_mul_ofReal, Complex.log_im, div_eq_mul_inv]
  have hlt : |u.arg / k| < Real.pi := by
    rw [abs_div, div_lt_iff₀ (by linarith)]
    have h1 : |u.arg| < Real.pi := abs_lt.2 ⟨Complex.neg_pi_lt_arg u,
      (Complex.arg_le_pi u).lt_of_ne (Complex.slitPlane_arg_ne_pi hu)⟩
    nlinarith [Real.pi_pos]
  obtain ⟨h1, h2⟩ := abs_lt.1 hlt
  have hl : Complex.log (u ^ (k : ℂ)⁻¹) = Complex.log u * (k : ℂ)⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero h0,
      Complex.log_exp (by rw [him]; exact h1) (by rw [him]; exact h2.le)]
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨?_, by simp [Complex.cpow_eq_zero_iff, h0]⟩, ?_⟩
  · rw [← Complex.log_im, hl, him]
    exact h2.ne
  · rw [← Complex.cpow_mul _ (by rw [him]; exact h1) (by rw [him]; exact h2.le),
      inv_mul_cancel_left₀ (by exact_mod_cast hk0)]

theorem rule22_nondegenerate_v2fractional_complex :
    rule22_nondegenerate.HoldsFX rule22_nondegenerate.heads .complex :=
  ⟨by simp [Supported, rule22_nondegenerate.heads, rule22.heads, Heads.denominator], fun E hE =>
    rule22_at (PowerCalc.complexWith E) (PowerAlg.complexWith E) (by
      simp only [rule22, rule22_nondegenerate, List.mem_cons, List.not_mem_nil]
      tauto) fun env hcs u p h1 h2 => by
      have hD : ReadsDenominator (Interp.complex.withExt E) :=
        hE Heads.denominator (by simp [rule22_nondegenerate.heads, rule22.heads]) _ rfl
      simp [rule22_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at hcs
      refine root_cases (PowerCalc.complexWith E) hD (hcs.2.1.imp (fun h q e => h q e.symm) (·.2.2)) h1 h2 fun hn => ?_
      have hu := h1.resolve_right fun h => h.2.elim hn
      have hk : ∃ k : ℝ, (Interp.complex.withExt E).ext.fn "k" [env "n"] = k ∧ 1 ≤ |k| := by
        rcases hcs.2.2.2 with ⟨-, h | h⟩ | ⟨-, h | h⟩
        · exact ⟨_, Complex.ext rfl (by simpa using h.2.1),
            (by simpa using h.2.2.le : (1 : ℝ) ≤ _).trans (le_abs_self _)⟩
        · exact ⟨1, by simpa using h, by simp⟩
        · exact ⟨_, Complex.ext rfl (by simpa using h.1),
            (le_neg.1 (by simpa using h.2.2.le : _ ≤ (-1 : ℝ))).trans (neg_le_abs _)⟩
        · exact ⟨-1, by simpa using h.symm, by simp⟩
      obtain ⟨k, hk, h1⟩ := hk
      rw [hk]
      have h3 := fun p => root_pow_complex p hu h1
      exact ⟨.inl hu, .inl (h3 0).1, (h3 p).2⟩⟩

theorem rule55_v2fractional_real : rule55.HoldsFX rule55.heads .real :=
  ⟨by simp [Supported, rule55.heads], fun E _ =>
    rule55_at (PowerCalc.realWith E) (FunCalc.realWith E) (ExpBase.real E) (fun _ h => h)
      fun _ _ s q L _ _ => ⟨exp_pow_real E L s, exp_pow_real E L q⟩⟩

theorem rule55_nondegenerate_v2fractional_complex :
    rule55_nondegenerate.HoldsFX rule55_nondegenerate.heads .complex :=
  ⟨by simp [Supported, rule55_nondegenerate.heads], fun E _ =>
    rule55_at (PowerCalc.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E) (by
      simp only [rule55, rule55_nondegenerate, List.mem_cons, List.not_mem_nil]
      tauto) fun env hcs s q L hs hq => by
      simp [rule55_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
        (PowerCalc.complexWith E).pow_neg_one, -mul_inv_rev, (Interp.complex.withExt E).toInt?_eq] at hcs
      obtain ⟨-, -, -, -, -, -, ⟨-, i, hi⟩, -, j, hj⟩ := hcs
      rw [← hs] at hi hj
      exact ⟨exp_pow_complex E L hi, exp_pow_complex E L (hq.trans hj)⟩⟩

theorem rule56_v2fractional_real : rule56.HoldsFX rule56.heads .real :=
  ⟨by simp [Supported, rule56.heads], fun E _ =>
    rule56_at (PowerCalc.realWith E) (FunCalc.realWith E) (ExpBase.real E) (fun _ h => h)
      fun _ _ s q L _ _ => ⟨exp_pow_real E L s, exp_pow_real E L q⟩⟩

theorem rule56_nondegenerate_v2fractional_complex :
    rule56_nondegenerate.HoldsFX rule56_nondegenerate.heads .complex :=
  ⟨by simp [Supported, rule56_nondegenerate.heads], fun E _ =>
    rule56_at (PowerCalc.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E) (by
      simp only [rule56, rule56_nondegenerate, List.mem_cons, List.not_mem_nil]
      tauto) fun env hcs s q L hs hq => by
      simp [rule56_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
        (PowerCalc.complexWith E).pow_neg_one, -mul_inv_rev, (Interp.complex.withExt E).toInt?_eq] at hcs
      obtain ⟨-, -, -, -, -, -, ⟨-, i, hi⟩, -, j, hj⟩ := hcs
      rw [← hs] at hi hj
      exact ⟨exp_pow_complex E L hi, exp_pow_complex E L (hq.trans hj)⟩⟩

end OSR.Rubi.S2_3
