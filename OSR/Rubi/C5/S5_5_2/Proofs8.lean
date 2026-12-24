module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_5_2.Proofs1
public import OSR.Rubi.C5.S5_5_2.Stated
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.2: the inverse secant of a reciprocal -/

namespace OSR.Rubi.S5_5_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule15.heads : List OSR.HeadSem := []

theorem rule15_by_parts [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule15] at ht ⊢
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

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_by_parts (.realWith E)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_by_parts (.complexWith E)⟩

noncomputable def rule16.heads : List OSR.HeadSem := []

theorem rule16_by_parts [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule16] at ht ⊢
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

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ => rule16_by_parts (.realWith E)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads], fun E _ => rule16_by_parts (.complexWith E)⟩

end

end OSR.Rubi.S5_5_2
