module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_5_2.Stated
public import OSR.Rubi.C5.S5_5_2.Stated4
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.2: substitution by the inverse function -/

namespace OSR.Rubi.S5_5_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule9.heads : List OSR.HeadSem := []

theorem rule9_subst (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals rule9.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule9] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨d0, hm⟩ := hc
  refine ⟨fun v => I.fn .arccos ((env "c" + env "d" * v))⁻¹, fun v => 1 * (env "d" * (I.root (1 - ((env "c" + env "d" * v))⁻¹ ^ 2) 2 * (env "c" + env "d" * v) ^ 2)⁻¹), fun _ => (1 * (P.pow (env "d") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos ((env "c" + env "d" * t))⁻¹ := by tauto
  have u0 : (env "c" + env "d" * t) ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => (env "c" + env "d" * v)) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨s0, hd⟩ := ic.arccos_inverse hu d0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sec_arccos L.fn u0 hf
  have eq : env "d" * env "e" + -1 * env "c" * env "f" + env "f" * ((env "c" + env "d" * t)) = env "d" * (env "e" + env "f" * t) := by ring
  obtain ⟨p1, p2, p3⟩ := L.pow_scale hs d0 hm (by tauto : P.powDefined (env "e" + env "f" * t) (env "m"))
  obtain ⟨p4, p5⟩ := L.pow_succ_exponent p1
  have c1 := L.alg.ne_zero _ _ p1
  have c2 := mul_ne_zero c1 d0
  simp only [a3, a4, eq, p3, p5]
  refine ⟨hd, mul_ne_zero one_ne_zero (mul_ne_zero d0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    clear eq hd hu
    generalize (env "c" + env "d" * t) = w at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ => rule9_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real powDefined_scale_real⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ => rule9_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex powDefined_scale_complex⟩

noncomputable def rule10.heads : List OSR.HeadSem := []

theorem rule10_subst (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals rule10.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule10] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨d0, hm⟩ := hc
  refine ⟨fun v => I.fn .arcsin ((env "c" + env "d" * v))⁻¹, fun v => (-1) * (env "d" * (I.root (1 - ((env "c" + env "d" * v))⁻¹ ^ 2) 2 * (env "c" + env "d" * v) ^ 2)⁻¹), fun _ => (-1 * (P.pow (env "d") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin ((env "c" + env "d" * t))⁻¹ := by tauto
  have u0 : (env "c" + env "d" * t) ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => (env "c" + env "d" * v)) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨s0, hd⟩ := ic.arcsin_inverse hu d0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.csc_arcsin L.fn u0 hf
  have eq : env "d" * env "e" + -1 * env "c" * env "f" + env "f" * ((env "c" + env "d" * t)) = env "d" * (env "e" + env "f" * t) := by ring
  obtain ⟨p1, p2, p3⟩ := L.pow_scale hs d0 hm (by tauto : P.powDefined (env "e" + env "f" * t) (env "m"))
  obtain ⟨p4, p5⟩ := L.pow_succ_exponent p1
  have c1 := L.alg.ne_zero _ _ p1
  have c2 := mul_ne_zero c1 d0
  simp only [a3, a4, eq, p3, p5]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero d0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    clear eq hd hu
    generalize (env "c" + env "d" * t) = w at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real powDefined_scale_real⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex powDefined_scale_complex⟩

theorem rule17_subst (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜)
    (_hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals rule17.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule17] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arccos ((env "a" + env "b" * v))⁻¹, fun v => 1 * (env "b" * (I.root (1 - ((env "a" + env "b" * v))⁻¹ ^ 2) 2 * (env "a" + env "b" * v) ^ 2)⁻¹), fun _ => (1 * (env "b")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos ((env "a" + env "b" * t))⁻¹ := by tauto
  have u0 : (env "a" + env "b" * t) ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => (env "a" + env "b" * v)) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  obtain ⟨s0, hd⟩ := ic.arccos_inverse hu b0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sec_arccos L.fn u0 hf
  have eq : -1 * env "a" * P.pow (env "b") (-1) + (env "a" + env "b" * t) * P.pow (env "b") (-1) = t := by
    rw [L.pow.pow_neg_one]
    field_simp
    ring
  have b1 : P.powDefined (env "b") (-1) := by simpa using L.pow.int_defined _ (-1) b0
  have ht1 := ht.1
  rw [← eq] at ht1
  simp only [a3, a4, eq]
  refine ⟨hd, mul_ne_zero one_ne_zero (mul_ne_zero b0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    clear eq hd hu
    generalize (env "a" + env "b" * t) = w at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real powDefined_scale_real⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex powDefined_scale_complex⟩

theorem rule18_subst (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜)
    (_hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals rule18.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule18] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arcsin ((env "a" + env "b" * v))⁻¹, fun v => (-1) * (env "b" * (I.root (1 - ((env "a" + env "b" * v))⁻¹ ^ 2) 2 * (env "a" + env "b" * v) ^ 2)⁻¹), fun _ => (-1 * (env "b")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin ((env "a" + env "b" * t))⁻¹ := by tauto
  have u0 : (env "a" + env "b" * t) ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => (env "a" + env "b" * v)) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  obtain ⟨s0, hd⟩ := ic.arcsin_inverse hu b0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.csc_arcsin L.fn u0 hf
  have eq : -1 * env "a" * P.pow (env "b") (-1) + (env "a" + env "b" * t) * P.pow (env "b") (-1) = t := by
    rw [L.pow.pow_neg_one]
    field_simp
    ring
  have b1 : P.powDefined (env "b") (-1) := by simpa using L.pow.int_defined _ (-1) b0
  have ht1 := ht.1
  rw [← eq] at ht1
  simp only [a3, a4, eq]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero b0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    clear eq hd hu
    generalize (env "a" + env "b" * t) = w at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real powDefined_scale_real⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex powDefined_scale_complex⟩

end

end OSR.Rubi.S5_5_2
