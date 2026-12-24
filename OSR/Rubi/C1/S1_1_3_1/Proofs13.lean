module

public import OSR.Rubi.C1.S1_1_3_1.Stated6
public import OSR.Toolkit.EllipticCubic
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md)

Rules #57 and #58 of the list: results in `EllipticF` for a cubic `a + b x³`.  Over ℂ the
points are left out where a root in the result has no value. -/

namespace OSR.Rubi.S1_1_3_1
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rule19_near (K : PowerCalc I P) (rd : ReadsF I F DF) (C : EllipticCalc I F E DF DE)
    (R : EllipticRoot I P) {T T' : 𝕜}
    (hT : T = I.root (2 + 1 * I.root 3 2) 2) (hT' : T' = I.root (2 - 1 * I.root 3 2) 2)
    (Q : CubicConstants I (1) (1 * I.root 3 2) (P.pow 3 4⁻¹) T T')
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (a0 : env "a" ≠ 0) (hcs : ∀ c ∈ rule19.conditions, CondF I P env c)
    (h : ∀ᶠ v in 𝓝 t, CubicOK I (1) (1 * I.root 3 2) (I.ext.fn "r" [env "b", env "a"]) (I.ext.fn "s" [env "b", env "a"])
      (fun v => env "a" + env "b" * v ^ 3) v) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule19.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule19.result)
        (evalF I P (Function.update env "x" t) rule19.body) t := by
  have p3 : ∀ u : 𝕜, P.pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  simp [rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one, K.pow_two, p3]
    at hcs ⊢
  generalize env "a" = a, env "b" = b at *
  generalize I.ext.fn "s" [b, a] = s, I.ext.fnDefined "s" [b, a] = ds, I.ext.fn "r" [b, a] = r, I.ext.fnDefined "r" [b, a] = dr at *
  obtain ⟨⟨ds0, s0⟩, ⟨dr0, -, hb⟩, -, b0⟩ := hcs
  have r0 : r ≠ 0 := fun h => mul_ne_zero b0 (pow_ne_zero 3 s0) (by rw [← hb, h]; ring)
  have n3 : (3 : 𝕜) ≠ 0 := by rw [← Q.three]; exact pow_ne_zero 4 Q.q_ne
  have n4 : (4 : 𝕜) ≠ 0 := by
    rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero Q.two Q.two
  have e3 := R.defined 3 4⁻¹ Q.def3 n3
  have q0 := Q.q_ne
  have T0 := Q.T_ne
  have k0 := Q.conj
  have d2 := Q.defT
  have d2' := Q.defT'
  have d3 := Q.def3
  obtain ⟨g1, g2, g3⟩ := cubic_F C R Q Rt (m := -7 + -(4 * I.root 3 2)) (by ring) s0 a0 (by fun_prop)
    (fun v => by linear_combination -(v ^ 3) * hb) h
  replace g3 := (g3.const_mul (2 * T * (P.pow 3 4⁻¹ * r)⁻¹)).congr_deriv (g' := (I.root (a + b * t ^ 3) 2)⁻¹) (by
    have := Q.two
    generalize P.pow 3 4⁻¹ = q at q0 ⊢
    field_simp)
  have h1 := h.mono fun v hv => hv.f.1
  have h2 := h.mono fun v hv => hv.f.ne R
  have h3 := h.mono fun v hv => hv.P
  have h4 := h.mono fun v hv => hv.Y.1
  have h5 := h.mono fun v hv => hv.X.1
  have h6 := h.mono fun v hv => hv.X.ne R
  subst hT hT'
  clear Q h
  simp only [one_mul, sub_eq_add_neg] at g1 g2 g3 h1 h2 h3 h4 h5 h6 d2 d2' T0
  refine ⟨?_, g3.congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact .inl n4
      | exact .inr e3
      | exact h3.mono fun v hv => .inl hv
      | exact (h2.and h6).mono fun v hv => .inl ⟨⟨⟨q0, r0⟩, hv.1⟩, hv.2⟩
  · simp only [mul_inv]
    ring

/-- RUBI 1.1.3.1 #57, over ℝ. -/
theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real := by
  refine ⟨ellipticF_supported_real, fun E₀ hE => ?_⟩
  intro env hcs t hF
  have K := PowerCalc.realWith E₀
  have Q := CubicConstants.real (σ := 1) E₀ (.inl rfl)
  have p3 : ∀ u : ℝ, (PowerExt.realWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have hcs' := hcs
  have hF' := hF
  simp [rule19, CondF, DefinedF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs' hF'
  obtain ⟨⟨-, s0⟩, ⟨-, -, hb⟩, ha, b0⟩ := hcs'
  have ha' : 0 < env "a" := ha
  refine rule19_near K (ReadsF.real hE) (EllipticCalc.real E₀) (EllipticRoot.real E₀) rfl rfl Q
    InvCalc.real.root env t ha'.ne' hcs ?_
  filter_upwards [hF'.1, hF'.2] with v h1 h2
  refine CubicOK.real (a := env "a") (.inl rfl) s0 (by linarith) (by linear_combination -(v ^ 3) * hb) ?_
  have h3 : RootOK (Interp.real.withExt E₀) (env "a" + env "b" * v ^ 3) :=
    RootOK.of_ne (EllipticRoot.real E₀) h1 (K.ne_of_closed_neg_one (by simpa using h2))
  exact real_pos_of_rootOK h3

theorem rule19_thin (E₀ : Ext ℂ) : CutThin (Interp.complex.withExt E₀) (PowerExt.complexWith E₀) "x"
    rule19.conditions rule19.body rule19.offCutComplex := by
  refine cutThin_near fun env hcs t => ?_
  have K := PowerCalc.complexWith E₀
  have p3 : ∀ u : ℂ, (PowerExt.complexWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have d3 := (CubicConstants.complex (σ := 1) E₀ (.inl rfl)).def3
  have w2 : (Interp.complex.withExt E₀).root 3 2 ^ 2 = 3 := (EllipticRoot.complex E₀).sq _ d3
  simp [rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs
  obtain ⟨⟨ds0, s0⟩, ⟨dr0, -, hb⟩, -, b0⟩ := hcs
  have r0 : ((Interp.complex.withExt E₀).ext.fn "r" [env "b", env "a"]) ≠ 0 := fun h => mul_ne_zero b0 (pow_ne_zero 3 s0) (by rw [← hb, h]; ring)
  filter_upwards [cubic_cuts (σ := 1) (ρ := 1 * (Interp.complex.withExt E₀).root 3 2) (by norm_num)
    (by linear_combination w2) r0 s0 t] with w hw e he
  obtain ⟨h1, h2, h3⟩ := hw
  simp only [rule19, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨h1.mono fun v hv => ?_, .inl (h2.congr fun v => ?_)⟩
    · simp only [one_mul, neg_mul] at hv
      simp [DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_two, K.pow_neg_one, d3, ds0, dr0, hv]
    · simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one, -mul_eq_mul_right_iff]
      ring
  · refine ⟨h1.mono fun v hv => ?_, .inl (h3.congr fun v => ?_)⟩
    · simp only [one_mul, neg_mul] at hv
      simp [DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_two, K.pow_neg_one, d3, ds0, dr0, hv]
    · simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one]

/-- RUBI 1.1.3.1 #57, over ℂ, off the cuts of the roots in the result. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule19]) ellipticF_supported_complex
    (fun E₀ _ => rule19_thin E₀) fun E₀ hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E₀
  have Q := CubicConstants.complex (σ := 1) E₀ (.inl rfl)
  have p3 : ∀ u : ℂ, (PowerExt.complexWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have hcs' := hcs
  have hF' := hF
  simp [rule19, CondF, DefinedF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs' hF'
  simp only [rule19, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hC
  simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one] at hC
  have ha := hcs'.2.2.1
  have a0 : env "a" ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl (0 : ℝ) ha.2.2
  refine rule19_near K (ReadsF.complex hE) (EllipticCalc.complex E₀) (EllipticRoot.complex E₀) rfl rfl Q
    InvCalc.complex.root env t a0 hcs ?_
  filter_upwards [hF'.1, hF'.2, hC.1, hC.2] with v h1 h2 h3 h4
  have h5 : RootOK (Interp.complex.withExt E₀) (env "a" + env "b" * v ^ 3) :=
    RootOK.of_ne (EllipticRoot.complex E₀) h1 (K.ne_of_closed_neg_one (by simpa using h2))
  have h6 := fun h0 : _ = _ => Complex.slitPlane_ne_zero h3
    (mul_eq_zero_of_right _ (inv_eq_zero.2 (pow_eq_zero_iff two_ne_zero |>.2 h0)))
  exact ⟨h5, by simpa using h6, rootOK_of_slit (by simpa [sub_eq_add_neg] using h3),
    rootOK_of_slit (by simpa using h4)⟩

theorem rule22_near (K : PowerCalc I P) (rd : ReadsF I F DF) (C : EllipticCalc I F E DF DE)
    (R : EllipticRoot I P) {T T' : 𝕜}
    (hT : T = I.root (2 + -1 * I.root 3 2) 2) (hT' : T' = I.root (2 - -1 * I.root 3 2) 2)
    (Q : CubicConstants I (-1) (-1 * I.root 3 2) (P.pow 3 4⁻¹) T T')
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (a0 : env "a" ≠ 0) (hcs : ∀ c ∈ rule22.conditions, CondF I P env c)
    (h : ∀ᶠ v in 𝓝 t, CubicOK I (-1) (-1 * I.root 3 2) (I.ext.fn "r" [env "b", env "a"]) (I.ext.fn "s" [env "b", env "a"])
      (fun v => env "a" + env "b" * v ^ 3) v) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule22.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule22.result)
        (evalF I P (Function.update env "x" t) rule22.body) t := by
  have p3 : ∀ u : 𝕜, P.pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  simp [rule22, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one, K.pow_two, p3]
    at hcs ⊢
  generalize env "a" = a, env "b" = b at *
  generalize I.ext.fn "s" [b, a] = s, I.ext.fnDefined "s" [b, a] = ds, I.ext.fn "r" [b, a] = r, I.ext.fnDefined "r" [b, a] = dr at *
  obtain ⟨⟨ds0, s0⟩, ⟨dr0, -, hb⟩, -, b0⟩ := hcs
  have r0 : r ≠ 0 := fun h => mul_ne_zero b0 (pow_ne_zero 3 s0) (by rw [← hb, h]; ring)
  have n3 : (3 : 𝕜) ≠ 0 := by rw [← Q.three]; exact pow_ne_zero 4 Q.q_ne
  have n4 : (4 : 𝕜) ≠ 0 := by
    rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero Q.two Q.two
  have e3 := R.defined 3 4⁻¹ Q.def3 n3
  have q0 := Q.q_ne
  have T0 := Q.T_ne
  have k0 := Q.conj
  have d2 := Q.defT
  have d2' := Q.defT'
  have d3 := Q.def3
  obtain ⟨g1, g2, g3⟩ := cubic_F C R Q Rt (m := -7 + 4 * I.root 3 2) (by ring) s0 a0 (by fun_prop)
    (fun v => by linear_combination -(v ^ 3) * hb) h
  replace g3 := (g3.const_mul (2 * T * (P.pow 3 4⁻¹ * r)⁻¹)).congr_deriv (g' := (I.root (a + b * t ^ 3) 2)⁻¹) (by
    have := Q.two
    generalize P.pow 3 4⁻¹ = q at q0 ⊢
    field_simp)
  have h1 := h.mono fun v hv => hv.f.1
  have h2 := h.mono fun v hv => hv.f.ne R
  have h3 := h.mono fun v hv => hv.P
  have h4 := h.mono fun v hv => hv.Y.1
  have h5 := h.mono fun v hv => hv.X.1
  have h6 := h.mono fun v hv => hv.X.ne R
  subst hT hT'
  clear Q h
  simp only [one_mul, neg_mul, sub_eq_add_neg, neg_neg] at g1 g2 g3 h1 h2 h3 h4 h5 h6 d2 d2' T0
  refine ⟨?_, g3.congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact .inl n4
      | exact .inr e3
      | exact h3.mono fun v hv => .inl hv
      | exact (h2.and h6).mono fun v hv => .inl ⟨⟨⟨q0, r0⟩, hv.1⟩, hv.2⟩
  · simp only [mul_inv]
    ring

/-- RUBI 1.1.3.1 #58, over ℝ. -/
theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real := by
  refine ⟨ellipticF_supported_real, fun E₀ hE => ?_⟩
  intro env hcs t hF
  have K := PowerCalc.realWith E₀
  have Q := CubicConstants.real (σ := -1) E₀ (.inr rfl)
  have p3 : ∀ u : ℝ, (PowerExt.realWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have hcs' := hcs
  have hF' := hF
  simp [rule22, CondF, DefinedF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs' hF'
  obtain ⟨⟨-, s0⟩, ⟨-, -, hb⟩, ha, b0⟩ := hcs'
  have ha' : env "a" < 0 := ha
  refine rule22_near K (ReadsF.real hE) (EllipticCalc.real E₀) (EllipticRoot.real E₀) rfl rfl Q
    InvCalc.real.root env t ha'.ne hcs ?_
  filter_upwards [hF'.1, hF'.2] with v h1 h2
  refine CubicOK.real (a := env "a") (.inr rfl) s0 (by linarith) (by linear_combination -(v ^ 3) * hb) ?_
  have h3 : RootOK (Interp.real.withExt E₀) (env "a" + env "b" * v ^ 3) :=
    RootOK.of_ne (EllipticRoot.real E₀) h1 (K.ne_of_closed_neg_one (by simpa using h2))
  exact real_pos_of_rootOK h3

theorem rule22_thin (E₀ : Ext ℂ) : CutThin (Interp.complex.withExt E₀) (PowerExt.complexWith E₀) "x"
    rule22.conditions rule22.body rule22.offCutComplex := by
  refine cutThin_near fun env hcs t => ?_
  have K := PowerCalc.complexWith E₀
  have p3 : ∀ u : ℂ, (PowerExt.complexWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have d3 := (CubicConstants.complex (σ := 1) E₀ (.inl rfl)).def3
  have w2 : (Interp.complex.withExt E₀).root 3 2 ^ 2 = 3 := (EllipticRoot.complex E₀).sq _ d3
  simp [rule22, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs
  obtain ⟨⟨ds0, s0⟩, ⟨dr0, -, hb⟩, -, b0⟩ := hcs
  have r0 : ((Interp.complex.withExt E₀).ext.fn "r" [env "b", env "a"]) ≠ 0 := fun h => mul_ne_zero b0 (pow_ne_zero 3 s0) (by rw [← hb, h]; ring)
  filter_upwards [cubic_cuts (σ := -1) (ρ := -1 * (Interp.complex.withExt E₀).root 3 2) (by norm_num)
    (by linear_combination w2) r0 s0 t] with w hw e he
  obtain ⟨h1, h2, h3⟩ := hw
  simp only [rule22, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨h1.mono fun v hv => ?_, .inl (h2.congr fun v => ?_)⟩
    · simp only [one_mul, neg_mul] at hv
      simp [DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_two, K.pow_neg_one, d3, ds0, dr0, hv]
    · simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one, -mul_eq_mul_right_iff]
      ring
  · refine ⟨h1.mono fun v hv => ?_, .inl (h3.congr fun v => ?_)⟩
    · simp only [one_mul, neg_mul] at hv
      simp [DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_two, K.pow_neg_one, d3, ds0, dr0, hv]
    · simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one]

/-- RUBI 1.1.3.1 #58, over ℂ, off the cuts of the roots in the result. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule22]) ellipticF_supported_complex
    (fun E₀ _ => rule22_thin E₀) fun E₀ hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E₀
  have Q := CubicConstants.complex (σ := -1) E₀ (.inr rfl)
  have p3 : ∀ u : ℂ, (PowerExt.complexWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have hcs' := hcs
  have hF' := hF
  simp [rule22, CondF, DefinedF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs' hF'
  simp only [rule22, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hC
  simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one] at hC
  have ha := hcs'.2.2.1
  have a0 : env "a" ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl (0 : ℝ) ha.2.2
  refine rule22_near K (ReadsF.complex hE) (EllipticCalc.complex E₀) (EllipticRoot.complex E₀) rfl rfl Q
    InvCalc.complex.root env t a0 hcs ?_
  filter_upwards [hF'.1, hF'.2, hC.1, hC.2] with v h1 h2 h3 h4
  have h5 : RootOK (Interp.complex.withExt E₀) (env "a" + env "b" * v ^ 3) :=
    RootOK.of_ne (EllipticRoot.complex E₀) h1 (K.ne_of_closed_neg_one (by simpa using h2))
  have h6 := fun h0 : _ = _ => Complex.slitPlane_ne_zero h3
    (mul_eq_zero_of_right _ (inv_eq_zero.2 (pow_eq_zero_iff two_ne_zero |>.2 h0)))
  exact ⟨h5, by simpa using h6, rootOK_of_slit (by simpa [sub_eq_add_neg] using h3),
    rootOK_of_slit (by simpa using h4)⟩

end

end OSR.Rubi.S1_1_3_1
