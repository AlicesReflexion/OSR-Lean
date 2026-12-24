module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_4.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: integration by parts with a power of `d + e x²`

`(d + e x²)^p` is a locally constant factor times `(1 - c² x²)^p`. -/

namespace OSR.Rubi.S5_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule27.heads : List OSR.HeadSem := []

theorem rule27_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule27] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := InverseWeight.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.lower_m_raise_p (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)).mul_const ((env "f" * (2 * env "e" * (env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "f" * (2 * env "e" * (env "p" + 1))⁻¹),
    fun v => -1 * env "f" ^ 2 * (env "m" + -1 * 1) * (2 * env "e" * (env "p" + 1))⁻¹,
    fun v => (env "b" * env "f" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X6 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule27_listRule23.heads : List OSR.HeadSem := []

theorem rule27_listRule23_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule27_listRule23.conditions rule27_listRule23.body rule27_listRule23.result rule27_listRule23.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule27_listRule23] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := InverseWeight.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.lower_m_raise_p (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)).mul_const ((env "f" * (2 * env "e" * (env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "f" * (2 * env "e" * (env "p" + 1))⁻¹),
    fun v => -1 * env "f" ^ 2 * (env "m" + -1 * 1) * (2 * env "e" * (env "p" + 1))⁻¹,
    fun v => (env "b" * env "f" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X6 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule27_listRule23_v2fractional_real : CRule.HoldsFX rule27_listRule23.heads rule27_listRule23 .real :=
  ⟨by simp [Supported, rule27_listRule23.heads], fun E _ => rule27_listRule23_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule27_listRule23_v2fractional_complex : CRule.HoldsFX rule27_listRule23.heads rule27_listRule23 .complex :=
  ⟨by simp [Supported, rule27_listRule23.heads], fun E _ => rule27_listRule23_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule28.heads : List OSR.HeadSem := []

theorem rule28_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule28] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := InverseWeight.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.lower_m_raise_p (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)).mul_const ((env "f" * (2 * env "e" * (env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "f" * (2 * env "e" * (env "p" + 1))⁻¹),
    fun v => -1 * env "f" ^ 2 * (env "m" + -1 * 1) * (2 * env "e" * (env "p" + 1))⁻¹,
    fun v => ((-(env "b" * env "f" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X6 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X8
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule28_listRule24.heads : List OSR.HeadSem := []

theorem rule28_listRule24_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule28_listRule24.conditions rule28_listRule24.body rule28_listRule24.result rule28_listRule24.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule28_listRule24] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := InverseWeight.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.lower_m_raise_p (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)).mul_const ((env "f" * (2 * env "e" * (env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "f" * (2 * env "e" * (env "p" + 1))⁻¹),
    fun v => -1 * env "f" ^ 2 * (env "m" + -1 * 1) * (2 * env "e" * (env "p" + 1))⁻¹,
    fun v => ((-(env "b" * env "f" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X6 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X8
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule28_listRule24_v2fractional_real : CRule.HoldsFX rule28_listRule24.heads rule28_listRule24 .real :=
  ⟨by simp [Supported, rule28_listRule24.heads], fun E _ => rule28_listRule24_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule28_listRule24_v2fractional_complex : CRule.HoldsFX rule28_listRule24.heads rule28_listRule24 .complex :=
  ⟨by simp [Supported, rule28_listRule24.heads], fun E _ => rule28_listRule24_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule29.heads : List OSR.HeadSem := []

theorem rule29_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule29] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := InverseWeight.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p4 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.raise_p (m₁ := env "m" + 1) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl (by ring) (by ring)).mul_const ((-1 * (2 * env "d" * env "f" * (env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (-1 * (2 * env "d" * env "f" * (env "p" + 1))⁻¹),
    fun v => (env "m" + 2 * env "p" + 3) * (2 * env "d" * (env "p" + 1))⁻¹,
    fun v => (env "b" * env "c" * env "n" * (2 * env "f" * (env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X8
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule30.heads : List OSR.HeadSem := []

theorem rule30_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule30] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := InverseWeight.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p4 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.raise_p (m₁ := env "m" + 1) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl (by ring) (by ring)).mul_const ((-1 * (2 * env "d" * env "f" * (env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (-1 * (2 * env "d" * env "f" * (env "p" + 1))⁻¹),
    fun v => (env "m" + 2 * env "p" + 3) * (2 * env "d" * (env "p" + 1))⁻¹,
    fun v => ((-(env "b" * env "c" * env "n" * (2 * env "f" * (env "p" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X8
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun E _ => rule30_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun E _ => rule30_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule30_listRule26.heads : List OSR.HeadSem := []

theorem rule30_listRule26_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule30_listRule26.conditions rule30_listRule26.body rule30_listRule26.result rule30_listRule26.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule30_listRule26] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := InverseWeight.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p4 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.raise_p (m₁ := env "m" + 1) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl (by ring) (by ring)).mul_const ((-1 * (2 * env "d" * env "f" * (env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (-1 * (2 * env "d" * env "f" * (env "p" + 1))⁻¹),
    fun v => (env "m" + 2 * env "p" + 3) * (2 * env "d" * (env "p" + 1))⁻¹,
    fun v => ((-(env "b" * env "c" * env "n" * (2 * env "f" * (env "p" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X8
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule30_listRule26_v2fractional_real : CRule.HoldsFX rule30_listRule26.heads rule30_listRule26 .real :=
  ⟨by simp [Supported, rule30_listRule26.heads], fun E _ => rule30_listRule26_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule30_listRule26_v2fractional_complex : CRule.HoldsFX rule30_listRule26.heads rule30_listRule26 .complex :=
  ⟨by simp [Supported, rule30_listRule26.heads], fun E _ => rule30_listRule26_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S5_1_4
