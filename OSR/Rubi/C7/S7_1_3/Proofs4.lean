module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_3.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedInverseFunctionFree

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.3: integration by parts with a power of `d + e x²`

`(d + e x²)^p` is a locally constant factor times `(1 + c² x²)^p`. -/

namespace OSR.Rubi.S7_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule6.heads : List OSR.HeadSem := []

theorem rule6_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule6] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp⟩ := hc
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
  have p1 := (InverseWeight.shift L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.lower_p_free (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw (by ring) (by ring) (by ring)
  replace D := D.mul_const ((2 * env "p" + 1)⁻¹)
  refine ⟨fun v => v * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((2 * env "p" + 1)⁻¹),
    fun v => (2 * env "d" * env "p" * (2 * env "p" + 1)⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (2 * env "p" + 1)⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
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

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule7.heads : List OSR.HeadSem := []

theorem rule7_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule7] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have he := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (3 * 2⁻¹) := by
    have := fun n : ℤ => three_halves_ne_int (𝕜 := 𝕜) n
    tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have p1 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have hy1 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := L.root_of_half _ (3 * 2⁻¹) 2 hy (by norm_num)
  have hy2 := (H.slope_root hy1).1
  have D := H.three_halves (n₀ := env "n" + -1 * 1) hy hw (by ring)
  replace D := D.mul_const ((env "d")⁻¹)
  refine ⟨fun v => v * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹ * ((env "d")⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "d")⁻¹)) * (I.root (1 + env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor_root_inv hy1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X1 at hy2 ⊢
    generalize I.root (1 + env "c" ^ 2 * t ^ 2) 2 = X2 at R0 ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (3 * 2⁻¹) = X3
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X5
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X6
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

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule8.heads : List OSR.HeadSem := []

theorem rule8_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule8] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp⟩ := hc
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
  have p1 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_p_free (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const (-(2 * env "d" * (env "p" + 1))⁻¹)
  refine ⟨fun v => v * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * (-(2 * env "d" * (env "p" + 1))⁻¹),
    fun v => ((2 * env "p" + 3) * (2 * env "d" * (env "p" + 1))⁻¹),
    fun v => (env "b" * env "c" * env "n" * (2 * (env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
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

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule11.heads : List OSR.HeadSem := []

theorem rule11_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule11] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hn, b0, c0⟩ := hc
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
  have p1 := (InverseWeight.shift L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_n_free (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hy hw (by ring) rfl
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => I.root (1 + env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "c" * (2 * env "p" + 1) * (env "b" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule11_listRule8.heads : List OSR.HeadSem := []

theorem rule11_listRule8_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule11_listRule8.conditions rule11_listRule8.body rule11_listRule8.result rule11_listRule8.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule11_listRule8] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hn, b0, c0⟩ := hc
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
  have p1 := (InverseWeight.shift L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_n_free (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hy hw (by ring) rfl
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => I.root (1 + env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "c" * (2 * env "p" + 1) * (env "b" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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

theorem rule11_listRule8_v2fractional_real : CRule.HoldsFX rule11_listRule8.heads rule11_listRule8 .real :=
  ⟨by simp [Supported, rule11_listRule8.heads], fun E _ => rule11_listRule8_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule11_listRule8_v2fractional_complex : CRule.HoldsFX rule11_listRule8.heads rule11_listRule8 .complex :=
  ⟨by simp [Supported, rule11_listRule8.heads], fun E _ => rule11_listRule8_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S7_1_3
