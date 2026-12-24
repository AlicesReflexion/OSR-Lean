module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_5_2.Proofs1
public import OSR.Rubi.C7.S7_5_2.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: the inverse hyperbolic secant of a reciprocal -/

namespace OSR.Rubi.S7_5_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule17_by_parts [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule17] at ht ⊢
  read_rule at ht ⊢
  have e1 : (env "c" * (env "a" + env "b" * P.pow t (env "n"))⁻¹)⁻¹ = env "a" * (env "c")⁻¹ + env "b" * P.pow t (env "n") * (env "c")⁻¹ := by
    rw [mul_inv, inv_inv]
    ring
  rw [e1] at ht
  have c0 : ¬env "c" = 0 := by
    intro h
    simp [h] at ht
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · rw [e1]
    ring
  all_goals tauto

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_by_parts (.realWith E)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_by_parts (.complexWith E)⟩

theorem rule18_by_parts [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule18] at ht ⊢
  read_rule at ht ⊢
  have e1 : (env "c" * (env "a" + env "b" * P.pow t (env "n"))⁻¹)⁻¹ = env "a" * (env "c")⁻¹ + env "b" * P.pow t (env "n") * (env "c")⁻¹ := by
    rw [mul_inv, inv_inv]
    ring
  rw [e1] at ht
  have c0 : ¬env "c" = 0 := by
    intro h
    simp [h] at ht
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · rw [e1]
    ring
  all_goals tauto

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_by_parts (.realWith E)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_by_parts (.complexWith E)⟩

end OSR.Rubi.S7_5_2
