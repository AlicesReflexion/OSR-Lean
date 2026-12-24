module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_3.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedInverseFunctionFree
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.3: integration by parts with arccosh

`(d + e x²)^p` with `e = -c² d` and `(d₁ + e₁ x)^p (d₂ + e₂ x)^p` with `e₁ = c d₁` and `e₂ = -c d₂` are locally constant
factors times `(1 + c x)^p (-1 + c x)^p`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule8.heads : List OSR.HeadSem := []

theorem rule8_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule8] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, d0⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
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
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have D := H.term_free ((hasDerivAt_id' t).fun_mul sR.2) hw (0) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (2⁻¹)
  refine ⟨fun v => (v * (I.root (env "d" + env "e" * v ^ 2) 2)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (2⁻¹),
    fun v => -(env "b" * env "c" * env "n" * 2⁻¹) * ((I.root (env "d" + env "e" * v ^ 2) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹),
    fun v => -(2⁻¹ : 𝕜) * ((I.root (env "d" + env "e" * v ^ 2) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    (((sR.mul sS.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    (((sR.mul sS.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X1 at ⊢
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X2 at z1 q1 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q1 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    field_simp (disch := first | assumption | norm_num1)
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

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ =>
    rule8_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ =>
    rule8_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule9.heads : List OSR.HeadSem := []

theorem rule9_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule9] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, k1, k2⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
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
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have D := H.term_free ((hasDerivAt_id' t).fun_mul sR.2) hw (0) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (2⁻¹)
  refine ⟨fun v => (v * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (2⁻¹),
    fun v => -(env "b" * env "c" * env "n" * 2⁻¹) * ((I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹),
    fun v => -(2⁻¹ : 𝕜) * ((I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    (((sR.mul sS.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    (((sR.mul sS.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X1 at ⊢
    generalize I.root (env "d1" + env "e1" * t) 2 = X2 at z1 q1 ⊢
    generalize I.root (env "d2" + env "e2" * t) 2 = X3 at z2 q2 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q2 ⊢
    try simp only [h₁, h₂]
    field_simp (disch := first | assumption | norm_num1)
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

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule10.heads : List OSR.HeadSem := []

theorem rule10_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule10] at hq hF ht ⊢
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
  have D := H.term_free ((hasDerivAt_id' t).fun_mul (H.Z_slope _ hz1).2) hw (0) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((2 * env "p" + 1)⁻¹)
  refine ⟨fun v => (v * (P.pow (env "d" + env "e" * v ^ 2) (env "p"))) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((2 * env "p" + 1)⁻¹),
    fun _ => 2 * env "d" * env "p" * (2 * env "p" + 1)⁻¹,
    fun v => -(env "b" * env "c" * env "n" * (2 * env "p" + 1)⁻¹) * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [wm1e, z1m1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X1 at ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X2 at zz1 ⊢
    generalize P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X3 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X4 at eb ⊢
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

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ =>
    rule10_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads], fun E _ =>
    rule10_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule11.heads : List OSR.HeadSem := []

theorem rule11_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.rec_two (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule11] at hq hF ht ⊢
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
  have D := H.term_free ((hasDerivAt_id' t).fun_mul (H.Z_slope _ ⟨hz1, hz2⟩).2) hw (0) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((2 * env "p" + 1)⁻¹)
  refine ⟨fun v => (v * (P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p"))) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((2 * env "p" + 1)⁻¹),
    fun _ => 2 * (env "d1" * env "d2") * env "p" * (2 * env "p" + 1)⁻¹,
    fun v => -(env "b" * env "c" * env "n" * (2 * env "p" + 1)⁻¹) * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [wm1e, z1m1e, z2m1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X1 at ⊢
    generalize P.pow (env "d1" + env "e1" * t) (env "p") = X2 at zz1 ⊢
    generalize P.pow (env "d2" + env "e2" * t) (env "p") = X3 at zz2 ⊢
    generalize P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X4 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X5 at eb ⊢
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

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ =>
    rule11_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ =>
    rule11_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule12.heads : List OSR.HeadSem := []

theorem rule12_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.rec_one fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule12] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  have he := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hh := fun n : ℤ => three_halves_ne_cast (𝕜 := 𝕜) n
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d" + env "e" * t ^ 2) (3 * 2⁻¹) := by tauto
  clear hh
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
  have hr1 := L.root_of_half _ (3 * 2⁻¹) 2 hz1 (by norm_num)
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
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have z31 : P.pow (env "d" + env "e" * t ^ 2) (3 * 2⁻¹) = I.root (env "d" + env "e" * t ^ 2) 2 * (env "d" + env "e" * t ^ 2) := by
    rw [show (3 * 2⁻¹ : 𝕜) = 2⁻¹ + ((1 : ℤ) : 𝕜) by push_cast; field_simp; norm_num, L.pow.pow_add_int _ _ _ y1, L.pow_half _ y1, zpow_one]
  have D := H.term_free ((hasDerivAt_id' t).fun_mul sR.inv.2) hw (0) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "d")⁻¹)
  refine ⟨fun v => (v * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "d")⁻¹),
    fun v => env "b" * env "c" * env "n" * (env "d")⁻¹ * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    (((sS.mul sR.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [wm1e, z31, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X1 at ⊢
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X2 at z1 q1 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q1 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    rw [show 1 + -1 * env "c" ^ 2 * t ^ 2 = -(A ^ 2 * B ^ 2) by rw [a2, b2]; ring]
    field_simp (disch := first | assumption | norm_num1)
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
      | (rw [show 1 + -1 * env "c" ^ 2 * t ^ 2 = -((1 + env "c" * t) * (-1 + env "c" * t)) by ring]
         exact neg_ne_zero.2 (mul_ne_zero A0 B0))
      | tauto

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ =>
    rule12_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ =>
    rule12_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule13.heads : List OSR.HeadSem := []

theorem rule13_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.rec_one fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule13] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hh := fun n : ℤ => three_halves_ne_cast (𝕜 := 𝕜) n
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d1" + env "e1" * t) (3 * 2⁻¹) := by tauto
  have hz2 : P.powDefined (env "d2" + env "e2" * t) (3 * 2⁻¹) := by tauto
  clear hh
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
  have hr1 := L.root_of_half _ (3 * 2⁻¹) 2 hz1 (by norm_num)
  have y2 := L.pow.ne_zero _ _ hz2
  have hr2 := L.root_of_half _ (3 * 2⁻¹) 2 hz2 (by norm_num)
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
  obtain ⟨wm1, wm1e⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have z31 : P.pow (env "d1" + env "e1" * t) (3 * 2⁻¹) = I.root (env "d1" + env "e1" * t) 2 * (env "d1" + env "e1" * t) := by
    rw [show (3 * 2⁻¹ : 𝕜) = 2⁻¹ + ((1 : ℤ) : 𝕜) by push_cast; field_simp; norm_num, L.pow.pow_add_int _ _ _ y1, L.pow_half _ y1, zpow_one]
  have z32 : P.pow (env "d2" + env "e2" * t) (3 * 2⁻¹) = I.root (env "d2" + env "e2" * t) 2 * (env "d2" + env "e2" * t) := by
    rw [show (3 * 2⁻¹ : 𝕜) = 2⁻¹ + ((1 : ℤ) : 𝕜) by push_cast; field_simp; norm_num, L.pow.pow_add_int _ _ _ y2, L.pow_half _ y2, zpow_one]
  have D := H.term_free ((hasDerivAt_id' t).fun_mul sR.inv.2) hw (0) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "d1" * env "d2")⁻¹)
  refine ⟨fun v => (v * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "d1" * env "d2")⁻¹),
    fun v => env "b" * env "c" * env "n" * (env "d1" * env "d2")⁻¹ * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    (((sS.mul sR.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [wm1e, z31, z32, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X1 at ⊢
    generalize I.root (env "d1" + env "e1" * t) 2 = X2 at z1 q1 ⊢
    generalize I.root (env "d2" + env "e2" * t) 2 = X3 at z2 q2 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q2 ⊢
    try simp only [h₁, h₂]
    rw [show 1 + -1 * env "c" ^ 2 * t ^ 2 = -(A ^ 2 * B ^ 2) by rw [a2, b2]; ring]
    field_simp (disch := first | assumption | norm_num1)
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
      | (rw [show 1 + -1 * env "c" ^ 2 * t ^ 2 = -((1 + env "c" * t) * (-1 + env "c" * t)) by ring]
         exact neg_ne_zero.2 (mul_ne_zero A0 B0))
      | tauto

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

end

end OSR.Rubi.S7_2_3
