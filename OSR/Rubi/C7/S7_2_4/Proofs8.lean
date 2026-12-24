module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_4.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: integration by parts with arccosh

`(d + e x²)^p` with `e = -c² d` and `(d₁ + e₁ x)^p (d₂ + e₂ x)^p` with `e₁ = c d₁` and `e₂ = -c d₂` are locally constant
factors times `(1 + c x)^p (-1 + c x)^p`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_2_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule3.heads : List OSR.HeadSem := []

theorem rule3_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.rec_one fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule3] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, np⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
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
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1p1, z1p1e⟩ := InverseWeight.shift L hz1 (1) (by push_cast; ring : env "p" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (1 + env "c" * t) (env "p") * I.root (1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2, L.pow_half _ A0]
  have hb : P.pow (-1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (-1 + env "c" * t) (env "p") * I.root (-1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2, L.pow_half _ B0]
  have ea := L.alg.ne_zero _ _ (h1 (env "p")).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p")).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have D := H.term_free ((H.Z_slope _ z1p1).2) hw (0) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => (P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((2 * env "e" * (env "p" + 1))⁻¹),
    fun v => -(env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹) * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [wm1e, z1p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X1 at ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X2 at zz1 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X3 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X4 at eb ⊢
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

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ =>
    rule3_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun E _ =>
    rule3_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule4.heads : List OSR.HeadSem := []

theorem rule4_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.rec_one fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule4] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, np⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have hz2 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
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
  have D := H.term_free ((H.Z_slope _ ⟨z1p1, z2p1⟩).2) hw (0) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((2 * (env "e1" * env "e2") * (env "p" + 1))⁻¹)
  refine ⟨fun v => (P.pow (env "d1" + env "e1" * v) (env "p" + 1) * P.pow (env "d2" + env "e2" * v) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((2 * (env "e1" * env "e2") * (env "p" + 1))⁻¹),
    fun v => -(env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹) * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [wm1e, z1p1e, z2p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X1 at ⊢
    generalize P.pow (env "d1" + env "e1" * t) (env "p") = X2 at zz1 ⊢
    generalize P.pow (env "d2" + env "e2" * t) (env "p") = X3 at zz2 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X4 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X5 at eb ⊢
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

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ =>
    rule4_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ =>
    rule4_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule6.heads : List OSR.HeadSem := []

theorem rule6_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.rec_one fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule6] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, hm, nm⟩ := hq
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
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹ * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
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
    have em : env "m" = -2 * env "p" + -3 := by linear_combination hm
    rw [em] at nm
    simp only [em]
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

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ =>
    rule6_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ =>
    rule6_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule7.heads : List OSR.HeadSem := []

theorem rule7_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.rec_one fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule7] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, hm, nm⟩ := hq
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
  replace D := D.mul_const (((env "d1" * env "d2") * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (P.pow (env "d1" + env "e1" * v) (env "p" + 1) * P.pow (env "d2" + env "e2" * v) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (((env "d1" * env "d2") * env "f" * (env "m" + 1))⁻¹),
    fun v => env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹ * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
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
    have em : env "m" = -2 * env "p" + -3 := by linear_combination hm
    rw [em] at nm
    simp only [em]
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

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    rule7_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    rule7_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule17.heads : List OSR.HeadSem := []

theorem rule17_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule17] at hq hF ht ⊢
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
  obtain ⟨xp1, xp1e⟩ := InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨xp2, xp2e⟩ := InverseWeight.shift L hx (2) (by push_cast; ring : env "m" + 2 = _)
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1m1, z1m1e⟩ := InverseWeight.shift L hz1 (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p") = P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (1 + env "c" * t) 2 := by
    rw [← L.pow_half _ A0, ← (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2]
    congr 1
    ring
  have hb : P.pow (-1 + env "c" * t) (env "p") = P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (-1 + env "c" * t) 2 := by
    rw [← L.pow_half _ B0, ← (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2]
    congr 1
    ring
  have ea := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have D := H.term hx (H.Z_slope _ hz1) hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (P.pow (env "d" + env "e" * v ^ 2) (env "p")) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 1))⁻¹),
    fun _ => -(2 * env "e" * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹),
    fun v => -(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹) * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xp1e, xp2e, wm1e, z1m1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3 at zz1 ⊢
    generalize P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X4 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X5 at eb ⊢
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

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    rule17_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    rule17_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule18.heads : List OSR.HeadSem := []

theorem rule18_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule18] at hq hF ht ⊢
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
  obtain ⟨xp1, xp1e⟩ := InverseWeight.shift L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨xp2, xp2e⟩ := InverseWeight.shift L hx (2) (by push_cast; ring : env "m" + 2 = _)
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1m1, z1m1e⟩ := InverseWeight.shift L hz1 (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  obtain ⟨z2m1, z2m1e⟩ := InverseWeight.shift L hz2 (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p") = P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (1 + env "c" * t) 2 := by
    rw [← L.pow_half _ A0, ← (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2]
    congr 1
    ring
  have hb : P.pow (-1 + env "c" * t) (env "p") = P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (-1 + env "c" * t) 2 := by
    rw [← L.pow_half _ B0, ← (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2]
    congr 1
    ring
  have ea := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have zz2 := L.alg.ne_zero _ _ hz2
  have D := H.term hx (H.Z_slope _ ⟨hz1, hz2⟩) hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 1))⁻¹),
    fun _ => -(2 * (env "e1" * env "e2") * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹),
    fun v => -(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹) * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xp1e, xp2e, wm1e, z1m1e, z2m1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d1" + env "e1" * t) (env "p") = X3 at zz1 ⊢
    generalize P.pow (env "d2" + env "e2" * t) (env "p") = X4 at zz2 ⊢
    generalize P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X5 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X6 at eb ⊢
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

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

end

end OSR.Rubi.S7_2_4
