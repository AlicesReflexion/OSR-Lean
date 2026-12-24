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

noncomputable def rule31.heads : List OSR.HeadSem := []

theorem rule31_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule31] at hc hF ht ⊢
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
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.lower_m (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)).mul_const ((env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => (env "b" * env "f" * env "n" * (env "c" * (env "m" + 2 * env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ => rule31_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads], fun E _ => rule31_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule32.heads : List OSR.HeadSem := []

theorem rule32_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule32] at hc hF ht ⊢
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
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.lower_m (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)).mul_const ((env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => ((-(env "b" * env "f" * env "n" * (env "c" * (env "m" + 2 * env "p" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ => rule32_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ => rule32_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule32_listRule28.heads : List OSR.HeadSem := []

theorem rule32_listRule28_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule32_listRule28.conditions rule32_listRule28.body rule32_listRule28.result rule32_listRule28.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule32_listRule28] at hc hF ht ⊢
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
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.lower_m (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)).mul_const ((env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => ((-(env "b" * env "f" * env "n" * (env "c" * (env "m" + 2 * env "p" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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

theorem rule32_listRule28_v2fractional_real : CRule.HoldsFX rule32_listRule28.heads rule32_listRule28 .real :=
  ⟨by simp [Supported, rule32_listRule28.heads], fun E _ => rule32_listRule28_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule32_listRule28_v2fractional_complex : CRule.HoldsFX rule32_listRule28.heads rule32_listRule28 .complex :=
  ⟨by simp [Supported, rule32_listRule28.heads], fun E _ => rule32_listRule28_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule35.heads : List OSR.HeadSem := []

theorem rule35_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule35] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := InverseWeight.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have p4 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.raise_n (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl).mul_const ((1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n" + 1) * (1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹),
    fun v => (env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 1) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X8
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

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule35_listRule31.heads : List OSR.HeadSem := []

theorem rule35_listRule31_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule35_listRule31.conditions rule35_listRule31.body rule35_listRule31.result rule35_listRule31.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule35_listRule31] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := InverseWeight.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have p4 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.raise_n (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl).mul_const ((1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n" + 1) * (1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹),
    fun v => (env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 1) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X8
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

theorem rule35_listRule31_v2fractional_real : CRule.HoldsFX rule35_listRule31.heads rule35_listRule31 .real :=
  ⟨by simp [Supported, rule35_listRule31.heads], fun E _ => rule35_listRule31_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule35_listRule31_v2fractional_complex : CRule.HoldsFX rule35_listRule31.heads rule35_listRule31 .complex :=
  ⟨by simp [Supported, rule35_listRule31.heads], fun E _ => rule35_listRule31_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule36.heads : List OSR.HeadSem := []

theorem rule36_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule36] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := InverseWeight.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have p4 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.raise_n (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl).mul_const ((-1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n" + 1) * (-1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => ((-(-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹),
    fun v => ((-(env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 1) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X8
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

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule36_listRule32.heads : List OSR.HeadSem := []

theorem rule36_listRule32_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule36_listRule32.conditions rule36_listRule32.body rule36_listRule32.result rule36_listRule32.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule36_listRule32] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := InverseWeight.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have p4 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.raise_n (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl).mul_const ((-1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n" + 1) * (-1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => ((-(-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹),
    fun v => ((-(env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 1) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X8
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

theorem rule36_listRule32_v2fractional_real : CRule.HoldsFX rule36_listRule32.heads rule36_listRule32 .real :=
  ⟨by simp [Supported, rule36_listRule32.heads], fun E _ => rule36_listRule32_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule36_listRule32_v2fractional_complex : CRule.HoldsFX rule36_listRule32.heads rule36_listRule32 .complex :=
  ⟨by simp [Supported, rule36_listRule32.heads], fun E _ => rule36_listRule32_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule45.heads : List OSR.HeadSem := []

theorem rule45_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule45] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := fun h => Y1 (pow_eq_zero_iff two_ne_zero |>.1 ((L.root_sq _ hy).trans h))
  have H := InverseWeight.arcsin L ic he (hF.mono fun v hv => by tauto) (Y0) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have D := (H.raise_n_root (m₁ := env "m" + -1 * 1) (n₁ := env "n" + 1) hx hy hw (by ring) rfl).mul_const ((1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n" + 1) * (1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor_root_inv hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at Y1 ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X5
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

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads], fun E _ => rule45_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨by simp [Supported, rule45.heads], fun E _ => rule45_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule45_listRule39.heads : List OSR.HeadSem := []

theorem rule45_listRule39_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule45_listRule39.conditions rule45_listRule39.body rule45_listRule39.result rule45_listRule39.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule45_listRule39] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := fun h => Y1 (pow_eq_zero_iff two_ne_zero |>.1 ((L.root_sq _ hy).trans h))
  have H := InverseWeight.arcsin L ic he (hF.mono fun v hv => by tauto) (Y0) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have D := (H.raise_n_root (m₁ := env "m" + -1 * 1) (n₁ := env "n" + 1) hx hy hw (by ring) rfl).mul_const ((1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n" + 1) * (1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor_root_inv hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at Y1 ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X5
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

theorem rule45_listRule39_v2fractional_real : CRule.HoldsFX rule45_listRule39.heads rule45_listRule39 .real :=
  ⟨by simp [Supported, rule45_listRule39.heads], fun E _ => rule45_listRule39_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule45_listRule39_v2fractional_complex : CRule.HoldsFX rule45_listRule39.heads rule45_listRule39 .complex :=
  ⟨by simp [Supported, rule45_listRule39.heads], fun E _ => rule45_listRule39_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule46.heads : List OSR.HeadSem := []

theorem rule46_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule46] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := fun h => Y1 (pow_eq_zero_iff two_ne_zero |>.1 ((L.root_sq _ hy).trans h))
  have H := InverseWeight.arccos L ic he (hF.mono fun v hv => by tauto) (Y0) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have D := (H.raise_n_root (m₁ := env "m" + -1 * 1) (n₁ := env "n" + 1) hx hy hw (by ring) rfl).mul_const ((-1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n" + 1) * (-1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => ((-(-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹))) * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor_root_inv hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at Y1 ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X5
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

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S5_1_4
