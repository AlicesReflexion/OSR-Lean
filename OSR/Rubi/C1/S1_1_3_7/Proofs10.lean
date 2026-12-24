module

public import OSR.Rubi.C1.S1_1_3_7.Stated6
public import OSR.Toolkit.EllipticCubic
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md)

Rules #38 and #40 of the list: results in `EllipticE` for a cubic `a + b x³`.  Over ℂ the
points are left out where a root in the result has no value. -/

namespace OSR.Rubi.S1_1_3_7
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rule29_near (K : PowerCalc I P) (rd : ReadsE I E DE) (C : EllipticCalc I F E DF DE)
    (R : EllipticRoot I P) {T T' : 𝕜}
    (hT : T = I.root (2 + 1 * I.root 3 2) 2) (hT' : T' = I.root (2 - 1 * I.root 3 2) 2)
    (Q : CubicConstants I (1) (1 * I.root 3 2) (P.pow 3 4⁻¹) T T')
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (a0 : env "a" ≠ 0) (hcs : ∀ c ∈ rule29.conditions, CondF I P env c)
    (h : ∀ᶠ v in 𝓝 t, CubicOK I (1) (1 * I.root 3 2) (I.ext.fn "s" [env "d", env "c"] * ((1 + -I.root 3 2) * env "d" * (env "c")⁻¹)) (I.ext.fn "s" [env "d", env "c"])
      (fun v => env "a" + env "b" * v ^ 3) v) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule29.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule29.result)
        (evalF I P (Function.update env "x" t) rule29.body) t := by
  have p3 : ∀ u : 𝕜, P.pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  simp [rule29, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one, K.pow_two, p3]
    at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  generalize I.ext.fn "s" [d, c] = s, I.ext.fnDefined "s" [d, c] = ds at *
  obtain ⟨⟨ds0, s0⟩, -, c0, d0, -, hbc⟩ := hcs
  have w2 : I.root 3 2 ^ 2 = 3 := R.sq _ Q.def3
  have w0 : 1 + -I.root 3 2 ≠ 0 := fun h => Q.two (by
    linear_combination (1 - -I.root 3 2) * -h - w2)
  have hb : a * (s * ((1 + -I.root 3 2) * d * c⁻¹)) ^ 3 = b * s ^ 3 := by
    field_simp
    linear_combination -hbc + a * d ^ 3 * (3 - I.root 3 2) * w2
  have hc : c * (s * ((1 + -I.root 3 2) * d * c⁻¹)) = (1 - 1 * I.root 3 2) * s * d := by
    field_simp; ring
  have r0 : s * ((1 + -I.root 3 2) * d * c⁻¹) ≠ 0 :=
    mul_ne_zero s0 (mul_ne_zero (mul_ne_zero w0 d0) (inv_ne_zero c0))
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
  obtain ⟨g1, g2, g3⟩ := cubic_E_sum C R Q Rt (m := -7 + -(4 * I.root 3 2)) (by ring) r0 s0 a0 hb hc h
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
      | exact .inl c0
      | exact h3.mono fun v hv => .inl ⟨⟨a0, s0, ⟨w0, d0⟩, c0⟩, hv⟩
      | exact (h2.and h6).mono fun v hv => .inl ⟨⟨⟨s0, ⟨w0, d0⟩, c0⟩, hv.1⟩, hv.2⟩
  · generalize s * ((1 + -I.root 3 2) * d * c⁻¹) = r at *
    simp only [mul_inv]
    ring

/-- RUBI 1.1.3.7 #38, over ℝ. -/
theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real := by
  refine ⟨ellipticE_supported_real, fun E₀ hE => ?_⟩
  intro env hcs t hF
  have K := PowerCalc.realWith E₀
  have Q := CubicConstants.real (σ := 1) E₀ (.inl rfl)
  have p3 : ∀ u : ℝ, (PowerExt.realWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have hcs' := hcs
  have hF' := hF
  simp [rule29, CondF, DefinedF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs' hF'
  obtain ⟨⟨-, s0⟩, ha, c0, d0, -, hbc⟩ := hcs'
  have w2 : (Interp.real.withExt E₀).root 3 2 ^ 2 = 3 := (EllipticRoot.real E₀).sq _ Q.def3
  have hb : env "a" * ((Interp.real.withExt E₀).ext.fn "s" [env "d", env "c"] * ((1 + -(Interp.real.withExt E₀).root 3 2) * env "d" * (env "c")⁻¹)) ^ 3 = env "b" * (Interp.real.withExt E₀).ext.fn "s" [env "d", env "c"] ^ 3 := by
    field_simp
    linear_combination -hbc + env "a" * env "d" ^ 3 * (3 - (Interp.real.withExt E₀).root 3 2) * w2
  have ha' : 0 < env "a" := ha
  refine rule29_near K (ReadsE.real hE) (EllipticCalc.real E₀) (EllipticRoot.real E₀) rfl rfl Q
    InvCalc.real.root env t ha'.ne' hcs ?_
  filter_upwards [hF'.1, hF'.2] with v h1 h2
  refine CubicOK.real (a := env "a") (.inl rfl) s0 (by linarith) (by linear_combination -(v ^ 3) * hb) ?_
  have h3 : RootOK (Interp.real.withExt E₀) (env "a" + env "b" * v ^ 3) :=
    RootOK.of_ne (EllipticRoot.real E₀) h1 (K.ne_of_closed_neg_one (by simpa using h2))
  exact real_pos_of_rootOK h3

theorem rule29_thin (E₀ : Ext ℂ) : CutThin (Interp.complex.withExt E₀) (PowerExt.complexWith E₀) "x"
    rule29.conditions rule29.body rule29.offCutComplex := by
  refine cutThin_near fun env hcs t => ?_
  have K := PowerCalc.complexWith E₀
  have p3 : ∀ u : ℂ, (PowerExt.complexWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have d3 := (CubicConstants.complex (σ := 1) E₀ (.inl rfl)).def3
  have w2 : (Interp.complex.withExt E₀).root 3 2 ^ 2 = 3 := (EllipticRoot.complex E₀).sq _ d3
  simp [rule29, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs
  obtain ⟨⟨ds0, s0⟩, -, c0, d0, -, -⟩ := hcs
  have w0 : 1 + -(Interp.complex.withExt E₀).root 3 2 ≠ 0 := fun h => two_ne_zero (α := ℂ) (by
    linear_combination (1 - -(Interp.complex.withExt E₀).root 3 2) * -h - w2)
  have r0 : ((Interp.complex.withExt E₀).ext.fn "s" [env "d", env "c"] * ((1 + -(Interp.complex.withExt E₀).root 3 2) * env "d" * (env "c")⁻¹)) ≠ 0 := mul_ne_zero s0 (mul_ne_zero (mul_ne_zero w0 d0) (inv_ne_zero c0))
  filter_upwards [cubic_cuts (σ := 1) (ρ := 1 * (Interp.complex.withExt E₀).root 3 2) (by norm_num)
    (by linear_combination w2) r0 s0 t] with w hw e he
  obtain ⟨h1, h2, h3⟩ := hw
  simp only [rule29, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨h1.mono fun v hv => ?_, .inl (h2.congr fun v => ?_)⟩
    · simp only [one_mul, neg_mul] at hv
      simp [DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_two, K.pow_neg_one, d3, ds0, c0, hv]
    · simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one, -mul_eq_mul_right_iff]
      ring
  · refine ⟨h1.mono fun v hv => ?_, .inl (h3.congr fun v => ?_)⟩
    · simp only [one_mul, neg_mul] at hv
      simp [DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_two, K.pow_neg_one, d3, ds0, c0, hv]
    · simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one]

/-- RUBI 1.1.3.7 #38, over ℂ, off the cuts of the roots in the result. -/
theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule29]) ellipticE_supported_complex
    (fun E₀ _ => rule29_thin E₀) fun E₀ hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E₀
  have Q := CubicConstants.complex (σ := 1) E₀ (.inl rfl)
  have p3 : ∀ u : ℂ, (PowerExt.complexWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have hcs' := hcs
  have hF' := hF
  simp [rule29, CondF, DefinedF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs' hF'
  simp only [rule29, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hC
  simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one] at hC
  have ha := hcs'.2.1
  have a0 : env "a" ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl (0 : ℝ) ha.2.2
  refine rule29_near K (ReadsE.complex hE) (EllipticCalc.complex E₀) (EllipticRoot.complex E₀) rfl rfl Q
    InvCalc.complex.root env t a0 hcs ?_
  filter_upwards [hF'.1, hF'.2, hC.1, hC.2] with v h1 h2 h3 h4
  have h5 : RootOK (Interp.complex.withExt E₀) (env "a" + env "b" * v ^ 3) :=
    RootOK.of_ne (EllipticRoot.complex E₀) h1 (K.ne_of_closed_neg_one (by simpa using h2))
  have h6 := fun h0 : _ = _ => Complex.slitPlane_ne_zero h3
    (mul_eq_zero_of_right _ (inv_eq_zero.2 (pow_eq_zero_iff two_ne_zero |>.2 h0)))
  exact ⟨h5, by simpa using h6, rootOK_of_slit (by simpa [sub_eq_add_neg] using h3),
    rootOK_of_slit (by simpa using h4)⟩

theorem rule31_near (K : PowerCalc I P) (rd : ReadsE I E DE) (C : EllipticCalc I F E DF DE)
    (R : EllipticRoot I P) {T T' : 𝕜}
    (hT : T = I.root (2 + -1 * I.root 3 2) 2) (hT' : T' = I.root (2 - -1 * I.root 3 2) 2)
    (Q : CubicConstants I (-1) (-1 * I.root 3 2) (P.pow 3 4⁻¹) T T')
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (a0 : env "a" ≠ 0) (hcs : ∀ c ∈ rule31.conditions, CondF I P env c)
    (h : ∀ᶠ v in 𝓝 t, CubicOK I (-1) (-1 * I.root 3 2) (I.ext.fn "s" [env "d", env "c"] * ((1 + I.root 3 2) * env "d" * (env "c")⁻¹)) (I.ext.fn "s" [env "d", env "c"])
      (fun v => env "a" + env "b" * v ^ 3) v) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule31.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule31.result)
        (evalF I P (Function.update env "x" t) rule31.body) t := by
  have p3 : ∀ u : 𝕜, P.pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  simp [rule31, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one, K.pow_two, p3]
    at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  generalize I.ext.fn "s" [d, c] = s, I.ext.fnDefined "s" [d, c] = ds at *
  obtain ⟨⟨ds0, s0⟩, -, c0, d0, -, hbc⟩ := hcs
  have w2 : I.root 3 2 ^ 2 = 3 := R.sq _ Q.def3
  have w0 : 1 + I.root 3 2 ≠ 0 := fun h => Q.two (by
    linear_combination (1 - I.root 3 2) * -h - w2)
  have hb : a * (s * ((1 + I.root 3 2) * d * c⁻¹)) ^ 3 = b * s ^ 3 := by
    field_simp
    linear_combination -hbc + a * d ^ 3 * (3 + I.root 3 2) * w2
  have hc : c * (s * ((1 + I.root 3 2) * d * c⁻¹)) = (1 - -1 * I.root 3 2) * s * d := by
    field_simp; ring
  have r0 : s * ((1 + I.root 3 2) * d * c⁻¹) ≠ 0 :=
    mul_ne_zero s0 (mul_ne_zero (mul_ne_zero w0 d0) (inv_ne_zero c0))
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
  obtain ⟨g1, g2, g3⟩ := cubic_E_sum C R Q Rt (m := -7 + 4 * I.root 3 2) (by ring) r0 s0 a0 hb hc h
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
      | exact .inl c0
      | exact h3.mono fun v hv => .inl ⟨⟨a0, s0, ⟨w0, d0⟩, c0⟩, hv⟩
      | exact (h2.and h6).mono fun v hv => .inl ⟨⟨⟨s0, ⟨w0, d0⟩, c0⟩, hv.1⟩, hv.2⟩
  · generalize s * ((1 + I.root 3 2) * d * c⁻¹) = r at *
    simp only [mul_inv]
    ring

/-- RUBI 1.1.3.7 #40, over ℝ. -/
theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real := by
  refine ⟨ellipticE_supported_real, fun E₀ hE => ?_⟩
  intro env hcs t hF
  have K := PowerCalc.realWith E₀
  have Q := CubicConstants.real (σ := -1) E₀ (.inr rfl)
  have p3 : ∀ u : ℝ, (PowerExt.realWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have hcs' := hcs
  have hF' := hF
  simp [rule31, CondF, DefinedF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs' hF'
  obtain ⟨⟨-, s0⟩, ha, c0, d0, -, hbc⟩ := hcs'
  have w2 : (Interp.real.withExt E₀).root 3 2 ^ 2 = 3 := (EllipticRoot.real E₀).sq _ Q.def3
  have hb : env "a" * ((Interp.real.withExt E₀).ext.fn "s" [env "d", env "c"] * ((1 + (Interp.real.withExt E₀).root 3 2) * env "d" * (env "c")⁻¹)) ^ 3 = env "b" * (Interp.real.withExt E₀).ext.fn "s" [env "d", env "c"] ^ 3 := by
    field_simp
    linear_combination -hbc + env "a" * env "d" ^ 3 * (3 + (Interp.real.withExt E₀).root 3 2) * w2
  have ha' : env "a" < 0 := ha
  refine rule31_near K (ReadsE.real hE) (EllipticCalc.real E₀) (EllipticRoot.real E₀) rfl rfl Q
    InvCalc.real.root env t ha'.ne hcs ?_
  filter_upwards [hF'.1, hF'.2] with v h1 h2
  refine CubicOK.real (a := env "a") (.inr rfl) s0 (by linarith) (by linear_combination -(v ^ 3) * hb) ?_
  have h3 : RootOK (Interp.real.withExt E₀) (env "a" + env "b" * v ^ 3) :=
    RootOK.of_ne (EllipticRoot.real E₀) h1 (K.ne_of_closed_neg_one (by simpa using h2))
  exact real_pos_of_rootOK h3

theorem rule31_thin (E₀ : Ext ℂ) : CutThin (Interp.complex.withExt E₀) (PowerExt.complexWith E₀) "x"
    rule31.conditions rule31.body rule31.offCutComplex := by
  refine cutThin_near fun env hcs t => ?_
  have K := PowerCalc.complexWith E₀
  have p3 : ∀ u : ℂ, (PowerExt.complexWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have d3 := (CubicConstants.complex (σ := 1) E₀ (.inl rfl)).def3
  have w2 : (Interp.complex.withExt E₀).root 3 2 ^ 2 = 3 := (EllipticRoot.complex E₀).sq _ d3
  simp [rule31, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs
  obtain ⟨⟨ds0, s0⟩, -, c0, d0, -, -⟩ := hcs
  have w0 : 1 + (Interp.complex.withExt E₀).root 3 2 ≠ 0 := fun h => two_ne_zero (α := ℂ) (by
    linear_combination (1 - (Interp.complex.withExt E₀).root 3 2) * -h - w2)
  have r0 : ((Interp.complex.withExt E₀).ext.fn "s" [env "d", env "c"] * ((1 + (Interp.complex.withExt E₀).root 3 2) * env "d" * (env "c")⁻¹)) ≠ 0 := mul_ne_zero s0 (mul_ne_zero (mul_ne_zero w0 d0) (inv_ne_zero c0))
  filter_upwards [cubic_cuts (σ := -1) (ρ := -1 * (Interp.complex.withExt E₀).root 3 2) (by norm_num)
    (by linear_combination w2) r0 s0 t] with w hw e he
  obtain ⟨h1, h2, h3⟩ := hw
  simp only [rule31, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨h1.mono fun v hv => ?_, .inl (h2.congr fun v => ?_)⟩
    · simp only [one_mul, neg_mul] at hv
      simp [DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_two, K.pow_neg_one, d3, ds0, c0, hv]
    · simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one, -mul_eq_mul_right_iff]
      ring
  · refine ⟨h1.mono fun v hv => ?_, .inl (h3.congr fun v => ?_)⟩
    · simp only [one_mul, neg_mul] at hv
      simp [DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_two, K.pow_neg_one, d3, ds0, c0, hv]
    · simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one]

/-- RUBI 1.1.3.7 #40, over ℂ, off the cuts of the roots in the result. -/
theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule31]) ellipticE_supported_complex
    (fun E₀ _ => rule31_thin E₀) fun E₀ hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E₀
  have Q := CubicConstants.complex (σ := -1) E₀ (.inr rfl)
  have p3 : ∀ u : ℂ, (PowerExt.complexWith E₀).pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
  have hcs' := hcs
  have hF' := hF
  simp [rule31, CondF, DefinedF, evalF, evalArgsF, K.pow_neg_one, p3] at hcs' hF'
  simp only [rule31, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hC
  simp [evalF, evalArgsF, K.pow_two, K.pow_neg_one] at hC
  have ha := hcs'.2.1
  have a0 : env "a" ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl (0 : ℝ) ha.2.2
  refine rule31_near K (ReadsE.complex hE) (EllipticCalc.complex E₀) (EllipticRoot.complex E₀) rfl rfl Q
    InvCalc.complex.root env t a0 hcs ?_
  filter_upwards [hF'.1, hF'.2, hC.1, hC.2] with v h1 h2 h3 h4
  have h5 : RootOK (Interp.complex.withExt E₀) (env "a" + env "b" * v ^ 3) :=
    RootOK.of_ne (EllipticRoot.complex E₀) h1 (K.ne_of_closed_neg_one (by simpa using h2))
  have h6 := fun h0 : _ = _ => Complex.slitPlane_ne_zero h3
    (mul_eq_zero_of_right _ (inv_eq_zero.2 (pow_eq_zero_iff two_ne_zero |>.2 h0)))
  exact ⟨h5, by simpa using h6, rootOK_of_slit (by simpa [sub_eq_add_neg] using h3),
    rootOK_of_slit (by simpa using h4)⟩

end

end OSR.Rubi.S1_1_3_7
