module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_6.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionBoundaryTerm
public import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: powers of `arcsin √(1 + b x²)` and `arccos √(1 + b x²)`, by substitution

With `y = √(1 + b x²)`: `1 - y² = -b x²`, and `√(-b x²)/(b x)` is locally constant. -/

namespace OSR.Rubi.S5_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `√(-b x²)/(b x)` is locally constant. -/
theorem hasDerivAt_root_quotient [CharZero 𝕜] (L : Laws I P) {b t : 𝕜} (b0 : b ≠ 0) (t0 : t ≠ 0)
    (h : I.rootDefined (-1 * b * t ^ 2) 2) :
    HasDerivAt (fun v => I.root (-1 * b * v ^ 2) 2 * (b * v)⁻¹) 0 t := by
  have w0 : -1 * b * t ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by simp) b0) (pow_ne_zero 2 t0)
  have h1 : HasDerivAt (fun v => -1 * b * v ^ 2) (-1 * b * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (-1 * b)
  have h2 := (L.deriv_root h1 h w0).1
  have h0 : HasDerivAt (fun v => b * v) b t := by simpa using (hasDerivAt_id' t).const_mul b
  have h3 := h0.fun_inv (mul_ne_zero b0 t0)
  refine (h2.fun_mul h3).congr_deriv ?_
  generalize I.root (-1 * b * t ^ 2) 2 = r
  field_simp
  ring

theorem rule32_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule32.conditions (away rule32.body rule32.excluded) rule32.result rule32.integrals rule32.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule32, away] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => I.root (1 + env "b" * v ^ 2) 2, fun v => env "b" * v * (I.root (1 + env "b" * v ^ 2) 2)⁻¹,
    fun v => I.root (-1 * env "b" * v ^ 2) 2 * (env "b" * v)⁻¹, fun _ => rfl, fun _ _ => rfl, fun t ht _ => ?_⟩
  have t0 : t ≠ 0 := by tauto
  have hU : I.rootDefined (1 + env "b" * t ^ 2) 2 := by tauto
  have Y0 : I.root (1 + env "b" * t ^ 2) 2 ≠ 0 := by tauto
  have eY := L.root_sq _ hU
  have U0 : 1 + env "b" * t ^ 2 ≠ 0 := fun h => Y0 (by simpa [h] using eY)
  have hf : I.fnDefined .arcsin (I.root (1 + env "b" * t ^ 2) 2) := by tauto
  have hr := ic.arcsin_root _ hf
  have e1 : 1 - I.root (1 + env "b" * t ^ 2) 2 ^ 2 = -1 * env "b" * t ^ 2 := by rw [eY]; ring
  have e2 : 1 + -1 * I.root (1 + env "b" * t ^ 2) 2 ^ 2 = -1 * env "b" * t ^ 2 := by rw [eY]; ring
  rw [e1] at hr
  have w0 : -1 * env "b" * t ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by simp) hc) (pow_ne_zero 2 t0)
  have r0 := L.root_ne hr w0
  have hu : HasDerivAt (fun v => 1 + env "b" * v ^ 2) (env "b" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "b")).const_add 1
  have hd := (L.deriv_root hu hU U0).1
  have k := mul_ne_zero hc t0
  simp only [e2]
  refine ⟨hd.congr_deriv ?_, mul_ne_zero k (inv_ne_zero Y0), hasDerivAt_root_quotient L hc t0 hr, ?_⟩
  · rw [show (1 + env "b" * t ^ 2)⁻¹ = (I.root (1 + env "b" * t ^ 2) 2 ^ 2)⁻¹ by rw [eY]]
    field_simp
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu e1 e2 eY
     generalize P.pow (I.fn .arcsin (I.root (1 + env "b" * t ^ 2) 2)) (env "n") = N at *
     generalize I.root (1 + env "b" * t ^ 2) 2 = y at *
     generalize I.root (-1 * env "b" * t ^ 2) 2 = s at *
     field_simp
     ring)

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule32_subst (.realWith E) (InvCalc.realWith E) openMaps_real⟩⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule32_subst (.complexWith E) (InvCalc.complexWith E) openMaps_complex⟩⟩

theorem rule33_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hM : OpenMaps 𝕜) (h1 : I.fnDefined .arccos (I.root 1 2) → I.fn .arccos (I.root 1 2) = 0) :
    AntiderivSubstHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals rule33.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule33] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => I.root (1 + env "b" * v ^ 2) 2, fun v => env "b" * v * (I.root (1 + env "b" * v ^ 2) 2)⁻¹,
    fun v => I.root (-1 * env "b" * v ^ 2) 2 * (env "b" * v)⁻¹, fun _ => rfl, fun _ _ => rfl, fun t ht _ => ?_⟩
  have t0 : t ≠ 0 := by
    rintro rfl
    refine L.pow.ne_zero _ _ (by tauto : P.powDefined (I.fn .arccos (I.root (1 + env "b" * 0 ^ 2) 2)) (env "n")) ?_
    simpa using h1 (by simpa using (by tauto : I.fnDefined .arccos (I.root (1 + env "b" * 0 ^ 2) 2)))
  have hU : I.rootDefined (1 + env "b" * t ^ 2) 2 := by tauto
  have Y0 : I.root (1 + env "b" * t ^ 2) 2 ≠ 0 := by tauto
  have eY := L.root_sq _ hU
  have U0 : 1 + env "b" * t ^ 2 ≠ 0 := fun h => Y0 (by simpa [h] using eY)
  have hf : I.fnDefined .arccos (I.root (1 + env "b" * t ^ 2) 2) := by tauto
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have e1 : 1 - I.root (1 + env "b" * t ^ 2) 2 ^ 2 = -1 * env "b" * t ^ 2 := by rw [eY]; ring
  have e2 : 1 + -1 * I.root (1 + env "b" * t ^ 2) 2 ^ 2 = -1 * env "b" * t ^ 2 := by rw [eY]; ring
  rw [e1] at hr
  have w0 : -1 * env "b" * t ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by simp) hc) (pow_ne_zero 2 t0)
  have r0 := L.root_ne hr w0
  have hu : HasDerivAt (fun v => 1 + env "b" * v ^ 2) (env "b" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "b")).const_add 1
  have hd := (L.deriv_root hu hU U0).1
  have k := mul_ne_zero hc t0
  simp only [e2]
  refine ⟨hd.congr_deriv ?_, mul_ne_zero k (inv_ne_zero Y0), hasDerivAt_root_quotient L hc t0 hr, ?_⟩
  · rw [show (1 + env "b" * t ^ 2)⁻¹ = (I.root (1 + env "b" * t ^ 2) 2 ^ 2)⁻¹ by rw [eY]]
    field_simp
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu e1 e2 eY
     generalize P.pow (I.fn .arccos (I.root (1 + env "b" * t ^ 2) 2)) (env "n") = N at *
     generalize I.root (1 + env "b" * t ^ 2) 2 = y at *
     generalize I.root (-1 * env "b" * t ^ 2) 2 = s at *
     field_simp)

noncomputable def rule33.heads : List OSR.HeadSem := []

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_subst (.realWith E) (InvCalc.realWith E) openMaps_real
    (fun _ => by change Real.arccos √1 = 0; simp)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_subst (.complexWith E) (InvCalc.complexWith E) openMaps_complex
    (fun h => by
      replace h : 1 - ((1 : ℂ) ^ (2⁻¹ : ℂ)) ^ 2 ∈ Complex.slitPlane := h
      simp at h)⟩

end

end OSR.Rubi.S5_1_6
