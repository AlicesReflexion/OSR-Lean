module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_4.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: integration by parts with arccosh and square roots

`(d + e x²)^p` with `e = -c² d` and `(d₁ + e₁ x)^p (d₂ + e₂ x)^p` with `e₁ = c d₁` and `e₂ = -c d₂` are locally constant
factors times `(1 + c x)^p (-1 + c x)^p`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_2_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule14.heads : List OSR.HeadSem := []

theorem rule14_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule14] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, nm, k1, k2⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have t0 : t ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  obtain ⟨h1, h2, h3, h4⟩ := hc.factors L c0 hN
  obtain ⟨g1, g2, A0⟩ := hc.root _ hN.self_of_nhds
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne g2 A0
  have b1 := L.root_ne g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eU : env "d1" + env "e1" * t = env "d1" * I.root (1 + env "c" * t) 2 ^ 2 := by
    rw [a2, h₁]
    ring
  have eV : env "d2" + env "e2" * t = -(env "d2" * I.root (-1 + env "c" * t) 2 ^ 2) := by
    rw [b2, h₂]
    ring
  have y1 : (env "d1" + env "e1" * t) ≠ 0 := by
    rw [eU]
    exact mul_ne_zero k1 (pow_ne_zero 2 a0)
  have y2 : (env "d2" + env "e2" * t) ≠ 0 := by
    rw [eV]
    exact neg_ne_zero.2 (mul_ne_zero k2 (pow_ne_zero 2 b1))
  have sR := split_root_slope hc ic L c0 hN h₁ h₂ hr1 hr2 y1 y2
  have sS := hc.root_slope ic L c0 hN
  have z1 := L.root_ne hr1 y1
  have q1 := L.root_sq _ hr1
  have z2 := L.root_ne hr2 y2
  have q2 := L.root_sq _ hr2
  replace q1 := q1.trans eU
  replace q2 := q2.trans eV
  have H := CoshWeight.split L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨xp1, xp1e⟩ := InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨xp2, xp2e⟩ := InverseWeight.shift L hx (2) (by push_cast; ring : env "m" + 2 = _)
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have D := H.term hx sR hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 1))⁻¹),
    fun v => -(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹) * ((I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹),
    fun v => -(env "c" ^ 2 * (env "f" ^ 2 * (env "m" + 1))⁻¹) * ((I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    (((sR.mul sS.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    (((sR.mul sS.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xp1e, xp2e, wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d1" + env "e1" * t) 2 = X3 at z1 q1 ⊢
    generalize I.root (env "d2" + env "e2" * t) 2 = X4 at z2 q2 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q2 ⊢
    try simp only [h₁, h₂]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nm; ring1) | norm_num1)
    try simp only [a2, b2, cube_of_sq a2, cube_of_sq b2, fourth_of_sq a2, fourth_of_sq b2]
    ring
  all_goals
    have hD := hN.self_of_nhds
    clear hF hN
    try simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero, false_or, not_or]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | exact .inr (by assumption)
      | exact .inr (h1 _).1
      | exact .inr (h1 _).2
      | exact L.alg.ne_zero _ _ (h1 _).1
      | exact L.alg.ne_zero _ _ (h1 _).2
      | tauto

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    rule14_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    rule14_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule15.heads : List OSR.HeadSem := []

theorem rule15_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule15] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, nm, d0⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have t0 : t ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  obtain ⟨h1, h2, h3, h4⟩ := hc.factors L c0 hN
  obtain ⟨g1, g2, A0⟩ := hc.root _ hN.self_of_nhds
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne g2 A0
  have b1 := L.root_ne g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eY : env "d" + env "e" * t ^ 2 = -(env "d" * (I.root (1 + env "c" * t) 2 ^ 2 * I.root (-1 + env "c" * t) 2 ^ 2)) := by
    rw [a2, b2]
    linear_combination t ^ 2 * he
  have y1 : (env "d" + env "e" * t ^ 2) ≠ 0 := by
    rw [eY]
    exact neg_ne_zero.2 (mul_ne_zero d0 (mul_ne_zero (pow_ne_zero 2 a0) (pow_ne_zero 2 b1)))
  have sR := quadratic_root_slope hc ic L c0 hN he hr1 y1
  have sS := hc.root_slope ic L c0 hN
  have z1 := L.root_ne hr1 y1
  have q1 := L.root_sq _ hr1
  replace q1 := q1.trans eY
  have H := CoshWeight.quadratic L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xp1, xp1e⟩ := InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have D := H.term hx sR hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "f" * (env "m" + 2))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (I.root (env "d" + env "e" * v ^ 2) 2) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 2))⁻¹),
    fun v => -(env "b" * env "c" * env "n" * (env "f" * (env "m" + 2))⁻¹) * ((I.root (env "d" + env "e" * v ^ 2) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹),
    fun v => -(env "m" + 2)⁻¹ * ((I.root (env "d" + env "e" * v ^ 2) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    (((sR.mul sS.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    (((sR.mul sS.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xp1e, wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at z1 q1 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q1 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nm; ring1) | norm_num1)
    try simp only [a2, b2, cube_of_sq a2, cube_of_sq b2, fourth_of_sq a2, fourth_of_sq b2]
    ring
  all_goals
    have hD := hN.self_of_nhds
    clear hF hN
    try simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero, false_or, not_or]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | exact .inr (by assumption)
      | exact .inr (h1 _).1
      | exact .inr (h1 _).2
      | exact L.alg.ne_zero _ _ (h1 _).1
      | exact L.alg.ne_zero _ _ (h1 _).2
      | tauto

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    rule15_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    rule15_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule16.heads : List OSR.HeadSem := []

theorem rule16_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule16] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, nm, k1, k2⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have t0 : t ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  obtain ⟨h1, h2, h3, h4⟩ := hc.factors L c0 hN
  obtain ⟨g1, g2, A0⟩ := hc.root _ hN.self_of_nhds
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne g2 A0
  have b1 := L.root_ne g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eU : env "d1" + env "e1" * t = env "d1" * I.root (1 + env "c" * t) 2 ^ 2 := by
    rw [a2, h₁]
    ring
  have eV : env "d2" + env "e2" * t = -(env "d2" * I.root (-1 + env "c" * t) 2 ^ 2) := by
    rw [b2, h₂]
    ring
  have y1 : (env "d1" + env "e1" * t) ≠ 0 := by
    rw [eU]
    exact mul_ne_zero k1 (pow_ne_zero 2 a0)
  have y2 : (env "d2" + env "e2" * t) ≠ 0 := by
    rw [eV]
    exact neg_ne_zero.2 (mul_ne_zero k2 (pow_ne_zero 2 b1))
  have sR := split_root_slope hc ic L c0 hN h₁ h₂ hr1 hr2 y1 y2
  have sS := hc.root_slope ic L c0 hN
  have z1 := L.root_ne hr1 y1
  have q1 := L.root_sq _ hr1
  have z2 := L.root_ne hr2 y2
  have q2 := L.root_sq _ hr2
  replace q1 := q1.trans eU
  replace q2 := q2.trans eV
  have H := CoshWeight.split L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨xp1, xp1e⟩ := InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have D := H.term hx sR hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "f" * (env "m" + 2))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 2))⁻¹),
    fun v => -(env "b" * env "c" * env "n" * (env "f" * (env "m" + 2))⁻¹) * ((I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹),
    fun v => -(env "m" + 2)⁻¹ * ((I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    (((sR.mul sS.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    (((sR.mul sS.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xp1e, wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d1" + env "e1" * t) 2 = X3 at z1 q1 ⊢
    generalize I.root (env "d2" + env "e2" * t) 2 = X4 at z2 q2 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q2 ⊢
    try simp only [h₁, h₂]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nm; ring1) | norm_num1)
    try simp only [a2, b2, cube_of_sq a2, cube_of_sq b2, fourth_of_sq a2, fourth_of_sq b2]
    ring
  all_goals
    have hD := hN.self_of_nhds
    clear hF hN
    try simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero, false_or, not_or]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | exact .inr (by assumption)
      | exact .inr (h1 _).1
      | exact .inr (h1 _).2
      | exact L.alg.ne_zero _ _ (h1 _).1
      | exact L.alg.ne_zero _ _ (h1 _).2
      | tauto

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ =>
    rule16_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads], fun E _ =>
    rule16_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule37.heads : List OSR.HeadSem := []

theorem rule37_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule37] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, nm⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have t0 : t ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  obtain ⟨h1, h2, h3, h4⟩ := hc.factors L c0 hN
  obtain ⟨g1, g2, A0⟩ := hc.root _ hN.self_of_nhds
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne g2 A0
  have b1 := L.root_ne g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eY : env "d" + env "e" * t ^ 2 = -(env "d" * (I.root (1 + env "c" * t) 2 ^ 2 * I.root (-1 + env "c" * t) 2 ^ 2)) := by
    rw [a2, b2]
    linear_combination t ^ 2 * he
  have y1 : (env "d" + env "e" * t ^ 2) ≠ 0 := ic.radicand_ne hr1 (by tauto)
  have sR := quadratic_root_slope hc ic L c0 hN he hr1 y1
  have sS := hc.root_slope ic L c0 hN
  have z1 := L.root_ne hr1 y1
  have q1 := L.root_sq _ hr1
  replace q1 := q1.trans eY
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := CoshWeight.quadratic L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xm2, xm2e⟩ := InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)
  obtain ⟨xm1, xm1e⟩ := InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have D := H.term hx sR hw (-1) (0) (by push_cast; ring : env "m" + -1 * 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (env "f" * (env "e" * env "m")⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * (I.root (env "d" + env "e" * v ^ 2) 2) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (env "f" * (env "e" * env "m")⁻¹),
    fun v => -(env "b" * env "f" * env "n" * (env "c" * env "m")⁻¹) * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹),
    fun _ => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * env "m")⁻¹, _,
    fun v z₁ z₂ => by ring, D,
    (((sS.mul sR.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xm2e, xm1e, wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at z1 q1 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q1 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nm; ring1) | norm_num1)
    try simp only [a2, b2, q1, cube_of_sq a2, cube_of_sq b2, fourth_of_sq a2, fourth_of_sq b2]
    ring
  all_goals
    have hD := hN.self_of_nhds
    clear hF hN
    try simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero, false_or, not_or]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | exact .inr (by assumption)
      | exact .inr (h1 _).1
      | exact .inr (h1 _).2
      | exact L.alg.ne_zero _ _ (h1 _).1
      | exact L.alg.ne_zero _ _ (h1 _).2
      | tauto

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads], fun E _ =>
    rule37_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads], fun E _ =>
    rule37_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule38.heads : List OSR.HeadSem := []

theorem rule38_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule38] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, nm⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have t0 : t ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  obtain ⟨h1, h2, h3, h4⟩ := hc.factors L c0 hN
  obtain ⟨g1, g2, A0⟩ := hc.root _ hN.self_of_nhds
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne g2 A0
  have b1 := L.root_ne g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eU : env "d1" + env "e1" * t = env "d1" * I.root (1 + env "c" * t) 2 ^ 2 := by
    rw [a2, h₁]
    ring
  have eV : env "d2" + env "e2" * t = -(env "d2" * I.root (-1 + env "c" * t) 2 ^ 2) := by
    rw [b2, h₂]
    ring
  have hrr : (I.root (env "d1" + env "e1" * t) 2 * I.root (env "d2" + env "e2" * t) 2) ≠ 0 := by tauto
  have y1 : (env "d1" + env "e1" * t) ≠ 0 := ic.radicand_ne hr1 (left_ne_zero_of_mul hrr)
  have y2 : (env "d2" + env "e2" * t) ≠ 0 := ic.radicand_ne hr2 (right_ne_zero_of_mul hrr)
  have sR := split_root_slope hc ic L c0 hN h₁ h₂ hr1 hr2 y1 y2
  have sS := hc.root_slope ic L c0 hN
  have z1 := L.root_ne hr1 y1
  have q1 := L.root_sq _ hr1
  have z2 := L.root_ne hr2 y2
  have q2 := L.root_sq _ hr2
  replace q1 := q1.trans eU
  replace q2 := q2.trans eV
  have k1 : env "d1" ≠ 0 := fun h => y1 (by rw [eU, h]; ring)
  have k2 : env "d2" ≠ 0 := fun h => y2 (by rw [eV, h]; ring)
  have H := CoshWeight.split L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨xm2, xm2e⟩ := InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)
  obtain ⟨xm1, xm1e⟩ := InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have D := H.term hx sR hw (-1) (0) (by push_cast; ring : env "m" + -1 * 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (env "f" * ((env "e1" * env "e2") * env "m")⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (env "f" * ((env "e1" * env "e2") * env "m")⁻¹),
    fun v => -(env "b" * env "f" * env "n" * (env "c" * env "m")⁻¹) * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)⁻¹),
    fun _ => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * env "m")⁻¹, _,
    fun v z₁ z₂ => by ring, D,
    (((sS.mul sR.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xm2e, xm1e, wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d1" + env "e1" * t) 2 = X3 at z1 q1 ⊢
    generalize I.root (env "d2" + env "e2" * t) 2 = X4 at z2 q2 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q2 ⊢
    try simp only [h₁, h₂]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nm; ring1) | norm_num1)
    try simp only [a2, b2, q1, q2, cube_of_sq a2, cube_of_sq b2, fourth_of_sq a2, fourth_of_sq b2]
    ring
  all_goals
    have hD := hN.self_of_nhds
    clear hF hN
    try simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero, false_or, not_or]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | exact .inr (by assumption)
      | exact .inr (h1 _).1
      | exact .inr (h1 _).2
      | exact L.alg.ne_zero _ _ (h1 _).1
      | exact L.alg.ne_zero _ _ (h1 _).2
      | tauto

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ =>
    rule38_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads], fun E _ =>
    rule38_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule43.heads : List OSR.HeadSem := []

theorem rule43_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  refine L.rec_one fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule43] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, nn, b0⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have t0 : t ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  obtain ⟨h1, h2, h3, h4⟩ := hc.factors L c0 hN
  obtain ⟨g1, g2, A0⟩ := hc.root _ hN.self_of_nhds
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne g2 A0
  have b1 := L.root_ne g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eY : env "d" + env "e" * t ^ 2 = -(env "d" * (I.root (1 + env "c" * t) 2 ^ 2 * I.root (-1 + env "c" * t) 2 ^ 2)) := by
    rw [a2, b2]
    linear_combination t ^ 2 * he
  have y1 : (env "d" + env "e" * t ^ 2) ≠ 0 := ic.radicand_ne hr1 (by tauto)
  have sR := quadratic_root_slope hc ic L c0 hN he hr1 y1
  have sS := hc.root_slope ic L c0 hN
  have z1 := L.root_ne hr1 y1
  have q1 := L.root_sq _ hr1
  replace q1 := q1.trans eY
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := CoshWeight.quadratic L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xm1, xm1e⟩ := InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨wp1, wp1e⟩ := InverseWeight.shift L hw (1) (by push_cast; ring : env "n" + 1 = _)
  have D := H.term hx (sS.mul sR.inv) hw (0) (1) (by push_cast; ring : env "m" = _) (by push_cast; ring : env "n" + 1 = _)
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => -(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    (((sS.mul sR.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xm1e, wp1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at z1 q1 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q1 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nn; ring1) | norm_num1)
    try simp only [a2, b2, q1, cube_of_sq a2, cube_of_sq b2, fourth_of_sq a2, fourth_of_sq b2]
    ring
  all_goals
    have hD := hN.self_of_nhds
    clear hF hN
    try simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero, false_or, not_or]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | exact .inr (by assumption)
      | exact .inr (h1 _).1
      | exact .inr (h1 _).2
      | exact L.alg.ne_zero _ _ (h1 _).1
      | exact L.alg.ne_zero _ _ (h1 _).2
      | tauto

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ =>
    rule43_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads], fun E _ =>
    rule43_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule44.heads : List OSR.HeadSem := []

theorem rule44_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  refine L.rec_one fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule44] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, nn, b0⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have t0 : t ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  obtain ⟨h1, h2, h3, h4⟩ := hc.factors L c0 hN
  obtain ⟨g1, g2, A0⟩ := hc.root _ hN.self_of_nhds
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne g2 A0
  have b1 := L.root_ne g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eU : env "d1" + env "e1" * t = env "d1" * I.root (1 + env "c" * t) 2 ^ 2 := by
    rw [a2, h₁]
    ring
  have eV : env "d2" + env "e2" * t = -(env "d2" * I.root (-1 + env "c" * t) 2 ^ 2) := by
    rw [b2, h₂]
    ring
  have hrr : (I.root (env "d1" + env "e1" * t) 2 * I.root (env "d2" + env "e2" * t) 2) ≠ 0 := by tauto
  have y1 : (env "d1" + env "e1" * t) ≠ 0 := ic.radicand_ne hr1 (left_ne_zero_of_mul hrr)
  have y2 : (env "d2" + env "e2" * t) ≠ 0 := ic.radicand_ne hr2 (right_ne_zero_of_mul hrr)
  have sR := split_root_slope hc ic L c0 hN h₁ h₂ hr1 hr2 y1 y2
  have sS := hc.root_slope ic L c0 hN
  have z1 := L.root_ne hr1 y1
  have q1 := L.root_sq _ hr1
  have z2 := L.root_ne hr2 y2
  have q2 := L.root_sq _ hr2
  replace q1 := q1.trans eU
  replace q2 := q2.trans eV
  have k1 : env "d1" ≠ 0 := fun h => y1 (by rw [eU, h]; ring)
  have k2 : env "d2" ≠ 0 := fun h => y2 (by rw [eV, h]; ring)
  have H := CoshWeight.split L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨xm1, xm1e⟩ := InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨wp1, wp1e⟩ := InverseWeight.shift L hw (1) (by push_cast; ring : env "n" + 1 = _)
  have D := H.term hx (sS.mul sR.inv) hw (0) (1) (by push_cast; ring : env "m" = _) (by push_cast; ring : env "n" + 1 = _)
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => -(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    (((sS.mul sR.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xm1e, wp1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d1" + env "e1" * t) 2 = X3 at z1 q1 ⊢
    generalize I.root (env "d2" + env "e2" * t) 2 = X4 at z2 q2 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q2 ⊢
    try simp only [h₁, h₂]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nn; ring1) | norm_num1)
    try simp only [a2, b2, q1, q2, cube_of_sq a2, cube_of_sq b2, fourth_of_sq a2, fourth_of_sq b2]
    ring
  all_goals
    have hD := hN.self_of_nhds
    clear hF hN
    try simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero, false_or, not_or]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | exact .inr (by assumption)
      | exact .inr (h1 _).1
      | exact .inr (h1 _).2
      | exact L.alg.ne_zero _ _ (h1 _).1
      | exact L.alg.ne_zero _ _ (h1 _).2
      | tauto

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads], fun E _ =>
    rule44_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads], fun E _ =>
    rule44_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

end

end OSR.Rubi.S7_2_4
