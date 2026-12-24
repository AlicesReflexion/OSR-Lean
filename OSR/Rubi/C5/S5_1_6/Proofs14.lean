module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_6.Stated
public import OSR.Rubi.C5.S5_1_6.Stated6
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: substitution by the inverse sine and cosine -/

namespace OSR.Rubi.S5_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule28.heads : List OSR.HeadSem := []

theorem rule28_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals rule28.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule28] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨a0, p0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "a" * P.pow v (env "p")), fun v => (I.root (1 - (env "a" * P.pow v (env "p")) ^ 2) 2)⁻¹ * (env "a" * (env "p" * P.pow v (env "p" + -1) * 1)), fun _ => (env "p")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "a" * P.pow t (env "p")) := by tauto
  have hp : P.powDefined t (env "p") := by tauto
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ hp
  have v0 := L.alg.ne_zero _ _ hp
  have hu : HasDerivAt (fun v => env "a" * P.pow v (env "p")) (env "a" * (env "p" * P.pow t (env "p" + -1) * 1)) t := (L.deriv_pow (hasDerivAt_id' t) (.inr hp)).const_mul (env "a")
  have e1 := L.pow.pow_add_int t (env "p") (-1) t0
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at e1
  have du0 : (env "a" * (env "p" * P.pow t (env "p" + -1) * 1)) ≠ 0 := by
    rw [e1]
    exact mul_ne_zero a0 (mul_ne_zero (mul_ne_zero p0 (mul_ne_zero v0 (inv_ne_zero t0))) one_ne_zero)
  have hg := hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "a" * P.pow v (env "p")))) hu du0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := mul_ne_zero a0 v0
  have k1 := L.fn.cot_of _ (by rw [a1]; exact u0)
  have k2 := L.fn.cot_eq (I.fn .arcsin (env "a" * P.pow t (env "p")))
  rw [a1, a2] at k2
  simp only [k2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) du0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu du0
     rw [e1]
     generalize P.pow t (env "p") = X at *
     generalize I.root _ 2 = s at *
     field_simp)

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex⟩

noncomputable def rule29.heads : List OSR.HeadSem := []

theorem rule29_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals rule29.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule29] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨a0, p0⟩ := hc
  refine ⟨fun v => I.fn .arccos (env "a" * P.pow v (env "p")), fun v => -(I.root (1 - (env "a" * P.pow v (env "p")) ^ 2) 2)⁻¹ * (env "a" * (env "p" * P.pow v (env "p" + -1) * 1)), fun _ => -1 * (env "p")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "a" * P.pow t (env "p")) := by tauto
  have hp : P.powDefined t (env "p") := by tauto
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ hp
  have v0 := L.alg.ne_zero _ _ hp
  have hu : HasDerivAt (fun v => env "a" * P.pow v (env "p")) (env "a" * (env "p" * P.pow t (env "p" + -1) * 1)) t := (L.deriv_pow (hasDerivAt_id' t) (.inr hp)).const_mul (env "a")
  have e1 := L.pow.pow_add_int t (env "p") (-1) t0
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at e1
  have du0 : (env "a" * (env "p" * P.pow t (env "p" + -1) * 1)) ≠ 0 := by
    rw [e1]
    exact mul_ne_zero a0 (mul_ne_zero (mul_ne_zero p0 (mul_ne_zero v0 (inv_ne_zero t0))) one_ne_zero)
  have hg := (ic.arccos_iff _).1 hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto : I.fnDefined .arccos (env "a" * P.pow v (env "p")))) hu du0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arccos _ hg z0).comp t hu
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := mul_ne_zero a0 v0
  have k1 := L.fn.tan_of _ (by rw [a1]; exact u0)
  have k2 := L.fn.tan_eq (I.fn .arccos (env "a" * P.pow t (env "p")))
  rw [a1, a2] at k2
  simp only [k2]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) du0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu du0
     rw [e1]
     generalize P.pow t (env "p") = X at *
     generalize I.root _ 2 = s at *
     field_simp)

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex⟩

theorem rule34_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals rule34.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule34] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arcsin (env "a" + env "b" * v), fun v => (I.root (1 - (env "a" + env "b" * v) ^ 2) 2)⁻¹ * env "b", fun _ => 1 * (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "a" + env "b" * t) := by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  have hg := hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "a" + env "b" * v))) hu b0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have e1 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * t) * (env "b")⁻¹ = t := by
    field_simp
    ring
  have pb : P.powDefined (env "b") (-1) := by simpa using L.pow.int_defined (env "b") (-1) b0
  have pe : P.pow (env "b") (-1) = (env "b")⁻¹ := by simpa using L.pow.pow_int (env "b") (-1)
  have e2 : (env "b")⁻¹ * (-env "a" + (env "a" + env "b" * t)) = t := by
    field_simp
    ring
  simp only [a1, a2, pe, e2, e1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun E _ => rule34_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads], fun E _ => rule34_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex⟩

theorem rule35_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals rule35.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule35] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arccos (env "a" + env "b" * v), fun v => -(I.root (1 - (env "a" + env "b" * v) ^ 2) 2)⁻¹ * env "b", fun _ => -1 * (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "a" + env "b" * t) := by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  have hg := (ic.arccos_iff _).1 hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto : I.fnDefined .arccos (env "a" + env "b" * v))) hu b0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arccos _ hg z0).comp t hu
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have e1 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * t) * (env "b")⁻¹ = t := by
    field_simp
    ring
  have pb : P.powDefined (env "b") (-1) := by simpa using L.pow.int_defined (env "b") (-1) b0
  have pe : P.pow (env "b") (-1) = (env "b")⁻¹ := by simpa using L.pow.pow_int (env "b") (-1)
  have e2 : (env "b")⁻¹ * (-env "a" + (env "a" + env "b" * t)) = t := by
    field_simp
    ring
  simp only [a1, a2, pe, e2, e1]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real⟩

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S5_1_6
