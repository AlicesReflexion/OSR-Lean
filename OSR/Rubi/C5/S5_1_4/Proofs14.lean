module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_4.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedInverseFunctionFree

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: integration by parts that raises a power of the integrand

`(d + e x²)^p` is a locally constant factor times `(1 - c² x²)^p`. -/

namespace OSR.Rubi.S5_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule3.heads : List OSR.HeadSem := []

theorem rule3_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule3] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsin L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
  replace e0 := e0 c0
  have p1 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_p_x (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const ((2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * ((2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X3
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X9
    simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule4.heads : List OSR.HeadSem := []

theorem rule4_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule4] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arccos L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
  replace e0 := e0 c0
  have p1 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_p_x (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const ((2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * ((2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (-(env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X3
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X9
    simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule7.heads : List OSR.HeadSem := []

theorem rule7_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule7] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsin L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_m (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)
  rw [show -1 * env "c" ^ 2 * env "d" * (env "m" + 2 * env "p" + 3) = 0 by rw [hz, mul_zero], zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X14
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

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
  obtain ⟨he, hz, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arccos L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_m (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)
  rw [show -1 * env "c" ^ 2 * env "d" * (env "m" + 2 * env "p" + 3) = 0 by rw [hz, mul_zero], zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => (env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X14
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule33.heads : List OSR.HeadSem := []

theorem rule33_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule33] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hn, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsin L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_n (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl
  rw [hz, mul_zero, zero_mul, zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X14
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule34.heads : List OSR.HeadSem := []

theorem rule34_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule34] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hn, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arccos L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_n (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl
  rw [hz, mul_zero, zero_mul, zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const (-(env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n" + 1) * (-(env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X14
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun E _ => rule34_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads], fun E _ => rule34_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S5_1_4
