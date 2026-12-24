module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_4.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedInverseFunctionFree

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: integration by parts with a power of `d + e x²`

`(d + e x²)^p` is a locally constant factor times `(1 + c² x²)^p`. -/

namespace OSR.Rubi.S7_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule2.heads : List OSR.HeadSem := []

theorem rule2_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule2] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  replace e0 := e0 c0
  have p1 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_p_x (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const ((2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (-(env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X3
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule2_listRule2.heads : List OSR.HeadSem := []

theorem rule2_listRule2_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule2_listRule2.conditions rule2_listRule2.body rule2_listRule2.result rule2_listRule2.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule2_listRule2] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  replace e0 := e0 c0
  have p1 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_p_x (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const ((2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (-(env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X3
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule2_listRule2_v2fractional_real : CRule.HoldsFX rule2_listRule2.heads rule2_listRule2 .real :=
  ⟨by simp [Supported, rule2_listRule2.heads], fun E _ => rule2_listRule2_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule2_listRule2_v2fractional_complex : CRule.HoldsFX rule2_listRule2.heads rule2_listRule2 .complex :=
  ⟨by simp [Supported, rule2_listRule2.heads], fun E _ => rule2_listRule2_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule4.heads : List OSR.HeadSem := []

theorem rule4_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule4] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_m (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)
  rw [show env "c" ^ 2 * env "d" * (env "m" + 2 * env "p" + 3) = 0 by linear_combination env "c" * env "d" * hz, zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule4_listRule4.heads : List OSR.HeadSem := []

theorem rule4_listRule4_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule4_listRule4.conditions rule4_listRule4.body rule4_listRule4.result rule4_listRule4.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule4_listRule4] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_m (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)
  rw [show env "c" ^ 2 * env "d" * (env "m" + 2 * env "p" + 3) = 0 by linear_combination env "c" * env "d" * hz, zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule4_listRule4_v2fractional_real : CRule.HoldsFX rule4_listRule4.heads rule4_listRule4 .real :=
  ⟨by simp [Supported, rule4_listRule4.heads], fun E _ => rule4_listRule4_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule4_listRule4_v2fractional_complex : CRule.HoldsFX rule4_listRule4.heads rule4_listRule4 .complex :=
  ⟨by simp [Supported, rule4_listRule4.heads], fun E _ => rule4_listRule4_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule10.heads : List OSR.HeadSem := []

theorem rule10_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule10] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, hd⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := by
    rw [he, show env "d" + env "c" ^ 2 * env "d" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) by ring]
    exact mul_ne_zero hd (ic.arcsinh_root _ hN).2
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have hy2 := (H.slope_root hy).1
  have D := H.lower_root (m₁ := env "m" + 1) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring)
  replace D := D.mul_const ((env "f" * (env "m" + 2))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * I.root (env "d" + env "e" * v ^ 2) 2 * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 2))⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 2))⁻¹)) * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + env "c" ^ 2 * v ^ 2) 2)⁻¹),
    fun v => ((env "m" + 2)⁻¹) * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + env "c" ^ 2 * v ^ 2) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor_root hy).const_mul _).congr_deriv (mul_zero _),
    ((H.factor_root hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X6 at hy2 ⊢
    generalize I.root (1 + env "c" ^ 2 * t ^ 2) 2 = X7 at R0 ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X9
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X10
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule11.heads : List OSR.HeadSem := []

theorem rule11_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule11] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hx (2) (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (InverseWeight.shift L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_m_lower_p (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl (by ring) (by ring) (by ring)
  replace D := D.mul_const ((env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 1))⁻¹),
    fun v => (-(2 * env "e" * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹)),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule12.heads : List OSR.HeadSem := []

theorem rule12_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule12] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.lower_p (m₁ := env "m" + 1) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring) (by ring) (by ring)
  replace D := D.mul_const ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => (2 * env "d" * env "p" * (env "m" + 2 * env "p" + 1)⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule12_listRule10.heads : List OSR.HeadSem := []

theorem rule12_listRule10_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule12_listRule10.conditions rule12_listRule10.body rule12_listRule10.result rule12_listRule10.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule12_listRule10] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.lower_p (m₁ := env "m" + 1) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring) (by ring) (by ring)
  replace D := D.mul_const ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => (2 * env "d" * env "p" * (env "m" + 2 * env "p" + 1)⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule12_listRule10_v2fractional_real : CRule.HoldsFX rule12_listRule10.heads rule12_listRule10 .real :=
  ⟨by simp [Supported, rule12_listRule10.heads], fun E _ => rule12_listRule10_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule12_listRule10_v2fractional_complex : CRule.HoldsFX rule12_listRule10.heads rule12_listRule10 .complex :=
  ⟨by simp [Supported, rule12_listRule10.heads], fun E _ => rule12_listRule10_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule13.heads : List OSR.HeadSem := []

theorem rule13_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule13] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hx (2) (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_m (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => (-(env "c" ^ 2 * (env "m" + 2 * env "p" + 3) * (env "f" ^ 2 * (env "m" + 1))⁻¹)),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule14.heads : List OSR.HeadSem := []

theorem rule14_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule14] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  replace e0 := e0 c0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.lower_m_raise_p (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)
  replace D := D.mul_const (env "f" * (2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * (env "f" * (2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (-(env "f" ^ 2 * (env "m" + -1 * 1) * (2 * env "e" * (env "p" + 1))⁻¹)),
    fun v => (-(env "b" * env "f" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule14_listRule12.heads : List OSR.HeadSem := []

theorem rule14_listRule12_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule14_listRule12.conditions rule14_listRule12.body rule14_listRule12.result rule14_listRule12.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule14_listRule12] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  replace e0 := e0 c0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.lower_m_raise_p (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)
  replace D := D.mul_const (env "f" * (2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * (env "f" * (2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (-(env "f" ^ 2 * (env "m" + -1 * 1) * (2 * env "e" * (env "p" + 1))⁻¹)),
    fun v => (-(env "b" * env "f" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule14_listRule12_v2fractional_real : CRule.HoldsFX rule14_listRule12.heads rule14_listRule12 .real :=
  ⟨by simp [Supported, rule14_listRule12.heads], fun E _ => rule14_listRule12_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule14_listRule12_v2fractional_complex : CRule.HoldsFX rule14_listRule12.heads rule14_listRule12 .complex :=
  ⟨by simp [Supported, rule14_listRule12.heads], fun E _ => rule14_listRule12_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S7_1_4
