module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_6.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionBoundaryTerm

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: substitution by `arcsinh`

For `s = arcsinh(u)`: `sinh s = u`, `cosh s = √(1 + u²)`, and `s' = u'/√(1 + u²)`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule12.heads : List OSR.HeadSem := []

theorem rule12_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals rule12.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule12] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨a0, p0⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "a" * P.pow v (env "p")), fun v => (I.root (1 + (env "a" * P.pow v (env "p")) ^ 2) 2)⁻¹ * (env "a" * (env "p" * P.pow v (env "p" + -1) * 1)),
    fun v => (env "p")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "a" * P.pow t (env "p")) := by tauto
  have hp : P.powDefined t (env "p") := by tauto
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ hp
  have v0 := L.alg.ne_zero _ _ hp
  have e1 := L.pow.pow_add_int t (env "p") (-1) t0
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at e1
  have du0 : env "a" * (env "p" * P.pow t (env "p" + -1) * 1) ≠ 0 := by
    rw [e1]
    exact mul_ne_zero a0 (mul_ne_zero (mul_ne_zero p0 (mul_ne_zero v0 (inv_ne_zero t0))) one_ne_zero)
  have hu : HasDerivAt (fun v => env "a" * P.pow v (env "p")) (env "a" * (env "p" * P.pow t (env "p" + -1) * 1)) t :=
    (L.deriv_pow (hasDerivAt_id' t) (.inr hp)).const_mul (env "a")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := mul_ne_zero a0 v0
  have k1 := L.fn.coth_of _ (by rw [a1]; exact u0)
  have k2 := L.fn.coth_eq (I.fn .arcsinh (env "a" * P.pow t (env "p")))
  simp only [k2, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) du0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     clear du0
     rw [e1]
     generalize P.pow t (env "p") = X at *
     generalize I.root _ 2 = s at *
     field_simp)

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)
    (.realWith E) openMaps_real⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)
    (.complexWith E) openMaps_complex⟩

noncomputable def rule15.heads : List OSR.HeadSem := []

theorem rule15_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals rule15.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule15] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arcsinh (env "a" + env "b" * v), fun v => (I.root (1 + (env "a" + env "b" * v) ^ 2) 2)⁻¹ * (env "b"),
    fun v => (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "a" + env "b" * t) := by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  simp only [a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)
    (.realWith E) openMaps_real⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)
    (.complexWith E) openMaps_complex⟩

noncomputable def rule16.heads : List OSR.HeadSem := []

theorem rule16_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals rule16.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule16] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arcsinh (env "a" + env "b" * v), fun v => (I.root (1 + (env "a" + env "b" * v) ^ 2) 2)⁻¹ * (env "b"),
    fun v => (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "a" + env "b" * t) := by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have e1 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * t) * (env "b")⁻¹ = t := by
    field_simp
    ring
  simp only [e1, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ => rule16_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)
    (.realWith E) openMaps_real⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads], fun E _ => rule16_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)
    (.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S7_1_6
