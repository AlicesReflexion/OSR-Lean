module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_4.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: integration by parts with arccosh, the exponent `p` rises

`(d + e x²)^p` with `e = -c² d` and `(d₁ + e₁ x)^p (d₂ + e₂ x)^p` with `e₁ = c d₁` and `e₂ = -c d₂` are locally constant
factors times `(1 + c x)^p (-1 + c x)^p`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_2_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule25.heads : List OSR.HeadSem := []

theorem rule25_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule25] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, np⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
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
  have y1 := L.pow.ne_zero _ _ hz1
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := CoshWeight.quadratic L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xm2, xm2e⟩ := InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)
  obtain ⟨xm1, xm1e⟩ := InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1p1, z1p1e⟩ := InverseWeight.shift L hz1 (1) (by push_cast; ring : env "p" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (1 + env "c" * t) (env "p") * I.root (1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2, L.pow_half _ A0]
  have hb : P.pow (-1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (-1 + env "c" * t) (env "p") * I.root (-1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2, L.pow_half _ B0]
  have ea := L.alg.ne_zero _ _ (h1 (env "p")).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p")).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have D := H.term hx (H.Z_slope _ z1p1) hw (-1) (0) (by push_cast; ring : env "m" + -1 * 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (env "f" * (2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * (P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (env "f" * (2 * env "e" * (env "p" + 1))⁻¹),
    fun _ => -(env "f" ^ 2 * (env "m" + -1 * 1) * (2 * env "e" * (env "p" + 1))⁻¹),
    fun v => -(env "b" * env "f" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹) * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xm2e, xm1e, wm1e, z1p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3 at zz1 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X4 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X5 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ np; ring1) | norm_num1)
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

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule26.heads : List OSR.HeadSem := []

theorem rule26_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule26] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, np⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have hz2 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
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
  have y1 := L.pow.ne_zero _ _ hz1
  have y2 := L.pow.ne_zero _ _ hz2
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
  obtain ⟨z1p1, z1p1e⟩ := InverseWeight.shift L hz1 (1) (by push_cast; ring : env "p" + 1 = _)
  obtain ⟨z2p1, z2p1e⟩ := InverseWeight.shift L hz2 (1) (by push_cast; ring : env "p" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (1 + env "c" * t) (env "p") * I.root (1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2, L.pow_half _ A0]
  have hb : P.pow (-1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (-1 + env "c" * t) (env "p") * I.root (-1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2, L.pow_half _ B0]
  have ea := L.alg.ne_zero _ _ (h1 (env "p")).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p")).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have zz2 := L.alg.ne_zero _ _ hz2
  have D := H.term hx (H.Z_slope _ ⟨z1p1, z2p1⟩) hw (-1) (0) (by push_cast; ring : env "m" + -1 * 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (env "f" * (2 * (env "e1" * env "e2") * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * (P.pow (env "d1" + env "e1" * v) (env "p" + 1) * P.pow (env "d2" + env "e2" * v) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (env "f" * (2 * (env "e1" * env "e2") * (env "p" + 1))⁻¹),
    fun _ => -(env "f" ^ 2 * (env "m" + -1 * 1) * (2 * (env "e1" * env "e2") * (env "p" + 1))⁻¹),
    fun v => -(env "b" * env "f" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹) * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xm2e, xm1e, wm1e, z1p1e, z2p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d1" + env "e1" * t) (env "p") = X3 at zz1 ⊢
    generalize P.pow (env "d2" + env "e2" * t) (env "p") = X4 at zz2 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X5 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X6 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [h₁, h₂]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ np; ring1) | norm_num1)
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

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads], fun E _ =>
    rule26_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads], fun E _ =>
    rule26_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule27.heads : List OSR.HeadSem := []

theorem rule27_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule27] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, np⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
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
  have y1 := L.pow.ne_zero _ _ hz1
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := CoshWeight.quadratic L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xp1, xp1e⟩ := InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1p1, z1p1e⟩ := InverseWeight.shift L hz1 (1) (by push_cast; ring : env "p" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (1 + env "c" * t) (env "p") * I.root (1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2, L.pow_half _ A0]
  have hb : P.pow (-1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (-1 + env "c" * t) (env "p") * I.root (-1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2, L.pow_half _ B0]
  have ea := L.alg.ne_zero _ _ (h1 (env "p")).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p")).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have D := H.term hx (H.Z_slope _ z1p1) hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (-(2 * env "d" * env "f" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (-(2 * env "d" * env "f" * (env "p" + 1))⁻¹),
    fun _ => (env "m" + 2 * env "p" + 3) * (2 * env "d" * (env "p" + 1))⁻¹,
    fun v => -(env "b" * env "c" * env "n" * (2 * env "f" * (env "p" + 1))⁻¹) * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xp1e, wm1e, z1p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3 at zz1 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X4 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X5 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ np; ring1) | norm_num1)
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

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule28.heads : List OSR.HeadSem := []

theorem rule28_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule28] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, np⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have hz2 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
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
  have y1 := L.pow.ne_zero _ _ hz1
  have y2 := L.pow.ne_zero _ _ hz2
  have k1 : env "d1" ≠ 0 := fun h => y1 (by rw [eU, h]; ring)
  have k2 : env "d2" ≠ 0 := fun h => y2 (by rw [eV, h]; ring)
  have H := CoshWeight.split L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨xp1, xp1e⟩ := InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1p1, z1p1e⟩ := InverseWeight.shift L hz1 (1) (by push_cast; ring : env "p" + 1 = _)
  obtain ⟨z2p1, z2p1e⟩ := InverseWeight.shift L hz2 (1) (by push_cast; ring : env "p" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (1 + env "c" * t) (env "p") * I.root (1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2, L.pow_half _ A0]
  have hb : P.pow (-1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (-1 + env "c" * t) (env "p") * I.root (-1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2, L.pow_half _ B0]
  have ea := L.alg.ne_zero _ _ (h1 (env "p")).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p")).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have zz2 := L.alg.ne_zero _ _ hz2
  have D := H.term hx (H.Z_slope _ ⟨z1p1, z2p1⟩) hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (-(2 * (env "d1" * env "d2") * env "f" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (P.pow (env "d1" + env "e1" * v) (env "p" + 1) * P.pow (env "d2" + env "e2" * v) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (-(2 * (env "d1" * env "d2") * env "f" * (env "p" + 1))⁻¹),
    fun _ => (env "m" + 2 * env "p" + 3) * (2 * (env "d1" * env "d2") * (env "p" + 1))⁻¹,
    fun v => -(env "b" * env "c" * env "n" * (2 * env "f" * (env "p" + 1))⁻¹) * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xp1e, wm1e, z1p1e, z2p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d1" + env "e1" * t) (env "p") = X3 at zz1 ⊢
    generalize P.pow (env "d2" + env "e2" * t) (env "p") = X4 at zz2 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X5 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X6 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [h₁, h₂]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ np; ring1) | norm_num1)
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

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ =>
    rule28_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun E _ =>
    rule28_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule29.heads : List OSR.HeadSem := []

theorem rule29_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule29] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, nm⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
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
  have y1 := L.pow.ne_zero _ _ hz1
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := CoshWeight.quadratic L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xm2, xm2e⟩ := InverseWeight.shift L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)
  obtain ⟨xm1, xm1e⟩ := InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1p1, z1p1e⟩ := InverseWeight.shift L hz1 (1) (by push_cast; ring : env "p" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (1 + env "c" * t) (env "p") * I.root (1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2, L.pow_half _ A0]
  have hb : P.pow (-1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (-1 + env "c" * t) (env "p") * I.root (-1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2, L.pow_half _ B0]
  have ea := L.alg.ne_zero _ _ (h1 (env "p")).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p")).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have D := H.term hx (H.Z_slope _ z1p1) hw (-1) (0) (by push_cast; ring : env "m" + -1 * 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * (P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun _ => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => -(env "b" * env "f" * env "n" * (env "c" * (env "m" + 2 * env "p" + 1))⁻¹) * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xm2e, xm1e, wm1e, z1p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3 at zz1 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X4 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X5 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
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

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ =>
    rule29_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads], fun E _ =>
    rule29_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule30.heads : List OSR.HeadSem := []

theorem rule30_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule30] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, nm⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have hz2 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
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
  have y1 := L.pow.ne_zero _ _ hz1
  have y2 := L.pow.ne_zero _ _ hz2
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
  obtain ⟨z1p1, z1p1e⟩ := InverseWeight.shift L hz1 (1) (by push_cast; ring : env "p" + 1 = _)
  obtain ⟨z2p1, z2p1e⟩ := InverseWeight.shift L hz2 (1) (by push_cast; ring : env "p" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (1 + env "c" * t) (env "p") * I.root (1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2, L.pow_half _ A0]
  have hb : P.pow (-1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (-1 + env "c" * t) (env "p") * I.root (-1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2, L.pow_half _ B0]
  have ea := L.alg.ne_zero _ _ (h1 (env "p")).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p")).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have zz2 := L.alg.ne_zero _ _ hz2
  have D := H.term hx (H.Z_slope _ ⟨z1p1, z2p1⟩) hw (-1) (0) (by push_cast; ring : env "m" + -1 * 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (env "f" * ((env "e1" * env "e2") * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * (P.pow (env "d1" + env "e1" * v) (env "p" + 1) * P.pow (env "d2" + env "e2" * v) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (env "f" * ((env "e1" * env "e2") * (env "m" + 2 * env "p" + 1))⁻¹),
    fun _ => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => -(env "b" * env "f" * env "n" * (env "c" * (env "m" + 2 * env "p" + 1))⁻¹) * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xm2e, xm1e, wm1e, z1p1e, z2p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d1" + env "e1" * t) (env "p") = X3 at zz1 ⊢
    generalize P.pow (env "d2" + env "e2" * t) (env "p") = X4 at zz2 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X5 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X6 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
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

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

end

end OSR.Rubi.S7_2_4
