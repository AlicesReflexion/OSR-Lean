module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_4.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedInverseFunctionFree

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: integration by parts with two new integrals

`(d + e x²)^p` is a locally constant factor times `(1 - c² x²)^p`, which is `d^p` if `p` is an integer or `d > 0`. -/

namespace OSR.Rubi.S5_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule11.heads : List OSR.HeadSem := []

theorem rule11_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule11] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hN : I.fnDefined .arcsin (env "c" * t) := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsin (a := 1) (b := 0) L ic he (hF.mono fun v hv => by tauto) Y0 (by simp)
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have hr := H.root
  have z0 := H.ne
  have d0 := H.d_ne
  have eQ : 1 - (env "c" * t) ^ 2 = 1 + -1 * env "c" ^ 2 * t ^ 2 := by ring
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have dA := (((ic.arcsin _ (hN) (eQ ▸ z0)).comp t hu).const_mul (env "b")).const_add (env "a")
  rw [eQ] at dA
  have r0 := ic.root_ne hr z0
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by
    rw [he1]
    ring
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have q1 : ∀ s, P.powDefined (1 + -1 * env "c" ^ 2 * t ^ 2) s := fun s => L.root_pow _ _ hr z0
  obtain ⟨k1, k2⟩ := L.alg.mul_base _ _ _ hp (eY ▸ hy) (q1 (env "p"))
  rw [← eY] at k2
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hx 2 (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (InverseWeight.shift L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have E0 := L.alg.ne_zero _ _ (q1 (env "p"))
  have D := (InverseWeight.raise_m_lower_p_one (W := fun v => env "a" + env "b" * I.fn .arcsin (env "c" * v))
    (w := (env "b" * env "c")) (p' := env "p" + -1 * 1 * 2⁻¹) L he1 d0 hr z0 (dA.congr_deriv (by ring)) hx hy
    (rfl : env "m" + 1 = _) (rfl : env "m" + 2 = _) (by ring : env "p" + -1 * 1 = _) (by ring)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") *
      (env "a" + env "b" * I.fn .arcsin (env "c" * v)) * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * env "c" * P.pow (env "d") (env "p") * (env "f" * (env "m" + 1))⁻¹),
    fun _ => -(2 * env "e" * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹), _, fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D dA hu
    beta_reduce
    rw [k2]
    generalize P.pow (env "f" * t) (env "m") = X1 at *
    generalize P.pow (env "f" * t) (env "m" + 1) = X2 at *
    generalize P.pow (env "f" * t) (env "m" + 2) = X3 at *
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X4 at *
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at *
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6 at *
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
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
  obtain ⟨he, hp, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hN : I.fnDefined .arccos (env "c" * t) := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arccos (a := 1) (b := 0) L ic he (hF.mono fun v hv => by tauto) Y0 (by simp)
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have hr := H.root
  have z0 := H.ne
  have d0 := H.d_ne
  have eQ : 1 - (env "c" * t) ^ 2 = 1 + -1 * env "c" ^ 2 * t ^ 2 := by ring
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have dA := (((ic.arccos _ ((ic.arccos_iff _).1 hN) (eQ ▸ z0)).comp t hu).const_mul (env "b")).const_add (env "a")
  rw [eQ] at dA
  have r0 := ic.root_ne hr z0
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by
    rw [he1]
    ring
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have q1 : ∀ s, P.powDefined (1 + -1 * env "c" ^ 2 * t ^ 2) s := fun s => L.root_pow _ _ hr z0
  obtain ⟨k1, k2⟩ := L.alg.mul_base _ _ _ hp (eY ▸ hy) (q1 (env "p"))
  rw [← eY] at k2
  have p1 := (InverseWeight.shift L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (InverseWeight.shift L hx 2 (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (InverseWeight.shift L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have E0 := L.alg.ne_zero _ _ (q1 (env "p"))
  have D := (InverseWeight.raise_m_lower_p_one (W := fun v => env "a" + env "b" * I.fn .arccos (env "c" * v))
    (w := -(env "b" * env "c")) (p' := env "p" + -1 * 1 * 2⁻¹) L he1 d0 hr z0 (dA.congr_deriv (by ring)) hx hy
    (rfl : env "m" + 1 = _) (rfl : env "m" + 2 = _) (by ring : env "p" + -1 * 1 = _) (by ring)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") *
      (env "a" + env "b" * I.fn .arccos (env "c" * v)) * (env "f" * (env "m" + 1))⁻¹,
    fun _ => env "b" * env "c" * P.pow (env "d") (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(2 * env "e" * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹), _, fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D dA hu
    beta_reduce
    rw [k2]
    generalize P.pow (env "f" * t) (env "m") = X1 at *
    generalize P.pow (env "f" * t) (env "m" + 1) = X2 at *
    generalize P.pow (env "f" * t) (env "m" + 2) = X3 at *
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X4 at *
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at *
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6 at *
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule21.heads : List OSR.HeadSem := []

theorem rule21_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule21] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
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
  have p2 := (InverseWeight.shift L hx (2) (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (InverseWeight.shift L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_m_lower_p (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl (by ring) (by ring) (by ring)
  replace D := D.mul_const ((env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * ((env "f" * (env "m" + 1))⁻¹),
    fun v => (-(2 * env "e" * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹)),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X14
    simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule21_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule21_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule22.heads : List OSR.HeadSem := []

theorem rule22_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule22] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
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
  have p2 := (InverseWeight.shift L hx (2) (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (InverseWeight.shift L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.pow_all (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.pow_all (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.pow_all (env "p" + 1 * 2⁻¹)
  have D := H.raise_m_lower_p (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl (by ring) (by ring) (by ring)
  replace D := D.mul_const ((env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * ((env "f" * (env "m" + 1))⁻¹),
    fun v => (-(2 * env "e" * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹)),
    fun v => (env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X14
    simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S5_1_4
