module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_5_1.Proofs1
public import OSR.Rubi.C5.S5_5_1.Stated
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: integration by parts of the inverse secant -/

namespace OSR.Rubi.S5_5_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule1.heads : List OSR.HeadSem := []

theorem rule1_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule1] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.arccos_inverse hu c0 u0 (hF.mono fun v hv => by tauto)
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
    ring
  have k1 := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have z2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  rw [z1] at hW s0 k1
  have hA := (hasDerivAt_id' t).fun_mul hW
  have q : ¬t * I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 s0
  refine ⟨fun v => v * I.fn .arccos (env "c" * v)⁻¹, fun _ => -1 * (env "c")⁻¹, _, fun v z => ?_, hA, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hu
    beta_reduce
    generalize I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.fn .arccos (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule2.heads : List OSR.HeadSem := []

theorem rule2_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule2] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.arcsin_inverse hu c0 u0 (hF.mono fun v hv => by tauto)
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
    ring
  have k1 := ic.arcsin_root _ hf
  have z2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  rw [z1] at hW s0 k1
  have hA := (hasDerivAt_id' t).fun_mul hW
  have q : ¬t * I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 s0
  refine ⟨fun v => v * I.fn .arcsin (env "c" * v)⁻¹, fun _ => (env "c")⁻¹, _, fun v z => ?_, hA, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hu
    beta_reduce
    generalize I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.fn .arcsin (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule7.heads : List OSR.HeadSem := []

theorem rule7_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule7] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.arccos_inverse hu c0 u0 (hF.mono fun v hv => by tauto)
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
    ring
  have k1 := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have z2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  rw [z1] at hW s0 k1
  have m1 : env "m" + 1 ≠ 0 := fun h => hc (by linear_combination h)
  have hU : P.powDefined (env "d" * t) (env "m") := by tauto
  have v0 := L.pow.ne_zero _ _ hU
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul v0
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have d2 := L.pow.shift_defined _ _ (-1) hU
  have e2 := L.pow.pow_add_int (env "d" * t) (env "m") (-1) v0
  have dU : HasDerivAt (fun v => env "d" * v) (env "d") t := by simpa using (hasDerivAt_id' t).const_mul (env "d")
  have q1 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 m1
  have q2 : ¬env "c" * (env "m" + 1) = 0 := mul_ne_zero c0 m1
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at d2 e2
  rw [show env "m" + -1 = env "m" + -1 * 1 by ring] at d2 e2
  refine ⟨fun v => P.pow (env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arccos (env "c" * v)⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun _ => -1 * env "b" * env "d" * (env "c" * (env "m" + 1))⁻¹,
    _, fun v z => ?_, hA, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hu
    beta_reduce
    rw [show env "m" + 1 + -1 = env "m" by ring, e1, e2]
    generalize P.pow (env "d" * t) (env "m") = X
    generalize env "m" + 1 = p at *
    generalize I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.fn .arccos (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule8.heads : List OSR.HeadSem := []

theorem rule8_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule8] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.arcsin_inverse hu c0 u0 (hF.mono fun v hv => by tauto)
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
    ring
  have k1 := ic.arcsin_root _ hf
  have z2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  rw [z1] at hW s0 k1
  have m1 : env "m" + 1 ≠ 0 := fun h => hc (by linear_combination h)
  have hU : P.powDefined (env "d" * t) (env "m") := by tauto
  have v0 := L.pow.ne_zero _ _ hU
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul v0
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have d2 := L.pow.shift_defined _ _ (-1) hU
  have e2 := L.pow.pow_add_int (env "d" * t) (env "m") (-1) v0
  have dU : HasDerivAt (fun v => env "d" * v) (env "d") t := by simpa using (hasDerivAt_id' t).const_mul (env "d")
  have q1 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 m1
  have q2 : ¬env "c" * (env "m" + 1) = 0 := mul_ne_zero c0 m1
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at d2 e2
  rw [show env "m" + -1 = env "m" + -1 * 1 by ring] at d2 e2
  refine ⟨fun v => P.pow (env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arcsin (env "c" * v)⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun _ => env "b" * env "d" * (env "c" * (env "m" + 1))⁻¹,
    _, fun v z => ?_, hA, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hu
    beta_reduce
    rw [show env "m" + 1 + -1 = env "m" by ring, e1, e2]
    generalize P.pow (env "d" * t) (env "m") = X
    generalize env "m" + 1 = p at *
    generalize I.root (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.fn .arcsin (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S5_5_1
