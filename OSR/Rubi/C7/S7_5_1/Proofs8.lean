module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_5_1.Stated
public import OSR.Toolkit.InverseHyperbolicSecant
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: substitution by the inverse function -/

namespace OSR.Rubi.S7_5_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_subst (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (V : CoshValues I) (hM : OpenMaps 𝕜)
    (_hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals rule3.substs := by
  refine L.subst_openMap_near hM fun env _ => ?_
  simp only [rule3]
  read_rule
  refine ⟨fun v => I.fn .arccosh ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (-1 + (env "c" * v)⁻¹) 2 * I.root (1 + (env "c" * v)⁻¹) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (env "c")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := hc'.arccosh_inverse ic hu c0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sech_arccosh L.fn u0 hf
  simp only [a3, a4]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root (-1 + _) 2 * I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (CoshValues.realWith E) openMaps_real powDefined_scale_real⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (CoshValues.complexWith E) openMaps_complex powDefined_scale_complex⟩

theorem rule4_subst (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜)
    (_hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals rule4.substs := by
  refine L.subst_openMap_near hM fun env _ => ?_
  simp only [rule4]
  read_rule
  refine ⟨fun v => I.fn .arcsinh ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (1 + ((env "c" * v))⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (env "c")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.arcsinh_inverse hu u0 hf
  obtain ⟨a1, a2, a3, a4⟩ := V.csch_arcsinh L.fn u0 hf
  simp only [a3, a4]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real powDefined_scale_real⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex powDefined_scale_complex⟩

theorem rule9_subst (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (V : CoshValues I) (hM : OpenMaps 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals rule9.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule9] at hc ⊢
  read_rule at hc ⊢
  have hm := hc
  refine ⟨fun v => I.fn .arccosh ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (-1 + (env "c" * v)⁻¹) 2 * I.root (1 + (env "c" * v)⁻¹) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (P.pow (env "c") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := hc'.arccosh_inverse ic hu c0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sech_arccosh L.fn u0 hf
  obtain ⟨p1, p2, p3⟩ := L.pow_scale hs c0 hm (by tauto : P.powDefined t (env "m"))
  obtain ⟨p4, p5⟩ := L.pow_succ_exponent p1
  obtain ⟨p6, p7⟩ := L.pow_succ_exponent p2
  have c1 := L.alg.ne_zero _ _ p1
  have c2 := mul_ne_zero c1 c0
  simp only [a3, a4, p7, p3, p5]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root (-1 + _) 2 * I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ => rule9_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (CoshValues.realWith E) openMaps_real powDefined_scale_real⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ => rule9_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (CoshValues.complexWith E) openMaps_complex powDefined_scale_complex⟩

theorem rule10_subst (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals rule10.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule10] at hc ⊢
  read_rule at hc ⊢
  have hm := hc
  refine ⟨fun v => I.fn .arcsinh ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (1 + ((env "c" * v))⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (P.pow (env "c") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.arcsinh_inverse hu u0 hf
  obtain ⟨a1, a2, a3, a4⟩ := V.csch_arcsinh L.fn u0 hf
  obtain ⟨p1, p2, p3⟩ := L.pow_scale hs c0 hm (by tauto : P.powDefined t (env "m"))
  obtain ⟨p4, p5⟩ := L.pow_succ_exponent p1
  obtain ⟨p6, p7⟩ := L.pow_succ_exponent p2
  have c1 := L.alg.ne_zero _ _ p1
  have c2 := mul_ne_zero c1 c0
  simp only [a3, a4, p7, p3, p5]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real powDefined_scale_real⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex powDefined_scale_complex⟩

end

end OSR.Rubi.S7_5_1
