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

noncomputable def rule19.heads : List OSR.HeadSem := []

theorem rule19_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule19] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, d1⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := ic.quadratic_ne he d1 (hF.mono fun v hv => by tauto)
  have H := InverseWeight.arcsin L ic he (hF.mono fun v hv => by tauto) (Y0) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "m" + 2) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have D := (H.lower_root (m₁ := env "m" + 1) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring)).mul_const ((env "f" * (env "m" + 2))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * I.root (env "d" + env "e" * v ^ 2) 2 * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "f" * (env "m" + 2))⁻¹,
    fun v => (-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 2))⁻¹) * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2)⁻¹),
    fun v => (env "m" + 2)⁻¹ * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor_root hy).const_mul _).congr_deriv (mul_zero _),
    ((H.factor_root hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X5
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

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule20.heads : List OSR.HeadSem := []

theorem rule20_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule20] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, d1⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := ic.quadratic_ne he d1 (hF.mono fun v hv => (ic.arccos_iff _).1 (by tauto))
  have H := InverseWeight.arccos L ic he (hF.mono fun v hv => by tauto) (Y0) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne
  have K0 : (env "m" + 2) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have D := (H.lower_root (m₁ := env "m" + 1) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring)).mul_const ((env "f" * (env "m" + 2))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * I.root (env "d" + env "e" * v ^ 2) 2 * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "f" * (env "m" + 2))⁻¹,
    fun v => ((-(-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 2))⁻¹))) * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2)⁻¹),
    fun v => (env "m" + 2)⁻¹ * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor_root hy).const_mul _).congr_deriv (mul_zero _),
    ((H.factor_root hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X5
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

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule23.heads : List OSR.HeadSem := []

theorem rule23_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule23] at hc hF ht ⊢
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
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p4 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.lower_p (m₁ := env "m" + 1) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring) (by ring) (by ring)).mul_const ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => 2 * env "d" * env "p" * (env "m" + 2 * env "p" + 1)⁻¹,
    fun v => (-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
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

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ => rule23_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads], fun E _ => rule23_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule23_listRule19.heads : List OSR.HeadSem := []

theorem rule23_listRule19_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule23_listRule19.conditions rule23_listRule19.body rule23_listRule19.result rule23_listRule19.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule23_listRule19] at hc hF ht ⊢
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
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p4 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.lower_p (m₁ := env "m" + 1) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring) (by ring) (by ring)).mul_const ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => 2 * env "d" * env "p" * (env "m" + 2 * env "p" + 1)⁻¹,
    fun v => (-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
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

theorem rule23_listRule19_v2fractional_real : CRule.HoldsFX rule23_listRule19.heads rule23_listRule19 .real :=
  ⟨by simp [Supported, rule23_listRule19.heads], fun E _ => rule23_listRule19_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule23_listRule19_v2fractional_complex : CRule.HoldsFX rule23_listRule19.heads rule23_listRule19 .complex :=
  ⟨by simp [Supported, rule23_listRule19.heads], fun E _ => rule23_listRule19_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule24.heads : List OSR.HeadSem := []

theorem rule24_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule24] at hc hF ht ⊢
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
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p3 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p4 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.lower_p (m₁ := env "m" + 1) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring) (by ring) (by ring)).mul_const ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => 2 * env "d" * env "p" * (env "m" + 2 * env "p" + 1)⁻¹,
    fun v => ((-(-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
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

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun E _ => rule24_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun E _ => rule24_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule25.heads : List OSR.HeadSem := []

theorem rule25_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule25] at hc hF ht ⊢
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
  have K0 : (env "m" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hx 2 (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.raise_m (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)).mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "d" * env "f" * (env "m" + 1))⁻¹,
    fun v => env "c" ^ 2 * (env "m" + 2 * env "p" + 3) * (env "f" ^ 2 * (env "m" + 1))⁻¹,
    fun v => (-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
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

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule26.heads : List OSR.HeadSem := []

theorem rule26_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule26] at hc hF ht ⊢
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
  have K0 : (env "m" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hx 2 (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (InverseWeight.shift L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := (H.raise_m (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)).mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "d" * env "f" * (env "m" + 1))⁻¹,
    fun v => env "c" ^ 2 * (env "m" + 2 * env "p" + 3) * (env "f" ^ 2 * (env "m" + 1))⁻¹,
    fun v => ((-(-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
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

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads], fun E _ => rule26_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads], fun E _ => rule26_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S5_1_4
