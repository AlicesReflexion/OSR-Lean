module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_5.Stated
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: substitution by the inverse sine and cosine -/

namespace OSR.Rubi.S5_1_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule1.heads : List OSR.HeadSem := []

theorem rule1_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals rule1.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule1] at hc ⊢
  read_rule at hc ⊢
  have c0 := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => 1, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "c" * v))) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have w0 : ¬env "d" + env "e" * t = 0 := by tauto
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  have k3 : ¬env "c" * (env "d" + env "e" * t) = 0 := mul_ne_zero c0 w0
  simp only [a1, a2, e1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     generalize env "d" + env "e" * t = w at *
     field_simp)

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex⟩

noncomputable def rule2.heads : List OSR.HeadSem := []

theorem rule2_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals rule2.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule2] at hc ⊢
  read_rule at hc ⊢
  have c0 := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => -1, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := (ic.arccos_iff _).1 hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto : I.fnDefined .arccos (env "c" * v))) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arccos _ hg z0).comp t hu
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have w0 : ¬env "d" + env "e" * t = 0 := by tauto
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  have k3 : ¬env "c" * (env "d" + env "e" * t) = 0 := mul_ne_zero c0 w0
  simp only [a1, a2, e1]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     generalize env "d" + env "e" * t = w at *
     field_simp)

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S5_1_5
