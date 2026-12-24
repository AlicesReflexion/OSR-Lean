module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_2.Stated
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.2: substitution by the inverse sine and cosine -/

namespace OSR.Rubi.S5_1_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule3.heads : List OSR.HeadSem := []

theorem rule3_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals rule3.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule3] at hc ⊢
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
  have t0 : t ≠ 0 := by tauto
  have u0 : I.sin (I.fn .arcsin (env "c" * t)) ≠ 0 := by rw [a1]; exact mul_ne_zero c0 t0
  have k1 := L.fn.cot_of _ u0
  have k2 := L.fn.cot_eq (I.fn .arcsin (env "c" * t))
  rw [a1, a2] at k2
  simp only [k2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S5_1_2
