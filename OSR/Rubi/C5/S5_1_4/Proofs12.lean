module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_4.Stated
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: substitution by the inverse sine and cosine -/

namespace OSR.Rubi.S5_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule5.heads : List OSR.HeadSem := []

theorem rule5_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals rule5.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule5] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨h1, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => (env "d")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "c" * v))) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have w0 : ¬t * (env "d" + env "e" * t ^ 2) = 0 := by tauto
  have t0 : t ≠ 0 := left_ne_zero_of_mul w0
  have e1 : env "d" + env "e" * t ^ 2 = env "d" * I.root (1 - (env "c" * t) ^ 2) 2 ^ 2 := by
    rw [ic.root_sq _ hr]
    linear_combination t ^ 2 * h1
  have d0 : env "d" ≠ 0 := fun h => right_ne_zero_of_mul w0 (by rw [e1, h, zero_mul])
  have k3 : ¬I.root (1 - (env "c" * t) ^ 2) 2 * (env "c" * t) = 0 := mul_ne_zero r0 (mul_ne_zero c0 t0)
  simp only [a1, a2, e1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S5_1_4
