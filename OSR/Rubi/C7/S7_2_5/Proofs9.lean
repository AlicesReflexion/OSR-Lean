module

public import OSR.Rubi.C7.S7_2_5.Stated4
public import OSR.Toolkit.General
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicCosine
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S7_2_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_complexCoefficients_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" rule14_complexCoefficients.conditions rule14_complexCoefficients.body rule14_complexCoefficients.result rule14_complexCoefficients.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule14_complexCoefficients with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rule14_complexCoefficients with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule14_complexCoefficients, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rule14_complexCoefficients_v2fractional_real : CRule.HoldsFX rule14_complexCoefficients.heads rule14_complexCoefficients .real :=
  ⟨by simp [Supported, rule14_complexCoefficients.heads], fun E _ => rule14_complexCoefficients_by_parts (.realWith E) (InvCalc.realWith
      E) (CoshCalc.realWith E)⟩

theorem rule14_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule14_complexCoefficients.heads rule14_complexCoefficients .complex :=
  ⟨by simp [Supported, rule14_complexCoefficients.heads], fun E _ => rule14_complexCoefficients_by_parts (.complexWith E)
      (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

theorem listRule27_complexCoefficients_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" listRule27_complexCoefficients.conditions listRule27_complexCoefficients.body listRule27_complexCoefficients.result
        listRule27_complexCoefficients.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule27_complexCoefficients with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule27_complexCoefficients with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule27_complexCoefficients, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem listRule27_complexCoefficients_v2fractional_real : CRule.HoldsFX listRule27_complexCoefficients.heads listRule27_complexCoefficients .real :=
  ⟨by simp [Supported, listRule27_complexCoefficients.heads], fun E _ => listRule27_complexCoefficients_by_parts (.realWith E)
      (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem listRule27_complexCoefficients_v2fractional_complex : CRule.HoldsFX listRule27_complexCoefficients.heads listRule27_complexCoefficients .complex :=
  ⟨by simp [Supported, listRule27_complexCoefficients.heads], fun E _ => listRule27_complexCoefficients_by_parts (.complexWith E)
      (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

theorem rule15_complexCoefficients_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule15_complexCoefficients.conditions
      rule15_complexCoefficients.body rule15_complexCoefficients.result
      rule15_complexCoefficients.integrals := by
  intro env hcs t hF
  simp [rule15_complexCoefficients, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, he2, hi1, ho1, hi2, hi3, ho4, -, -, -, -⟩ := hcs
  have hv1 : e1 = -(-(c * d1)) := by linear_combination he1
  subst hv1
  clear he1
  have hv2 : e2 = -(c * d2) := by linear_combination he2
  subst hv2
  clear he2
  have ho1n := oc.ne _ _ ho1
  have ho4n := oc.ne _ _ ho4
  have hbdn := chc.mul_near ic hbd
  have hbdr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbdn.1.mono fun _ h => h.1
  have hbds5 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbdn.2.mono fun _ h => Or.inl h.1
  have hbdr7 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbdn.1.mono fun _ h => h.2
  have hbds7 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbdn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdr52 := ic.root_sq _ hbdr5.self_of_nhds
  have hbds5u0 := ic.radicand_ne hbdr5.self_of_nhds (K.ne_of_closed_neg_one hbds5.self_of_nhds)
  have hbds50 := K.ne_of_closed_neg_one hbds5.self_of_nhds
  have hbdr72 := ic.root_sq _ hbdr7.self_of_nhds
  have hbds7u0 := ic.radicand_ne hbdr7.self_of_nhds (K.ne_of_closed_neg_one hbds7.self_of_nhds)
  have hbds70 := K.ne_of_closed_neg_one hbds7.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdr5 hbds5 hbdr7 hbds7 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W1 at *
  generalize P.pow (d1 + (-(-(c * d1))) * t) p = W2 at *
  generalize P.pow (d2 + (-(c * d2)) * t) p = W3 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (f + g * t) m = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d1 + (-(-(c * d1))) * t = z2 at *
  generalize hz3 : d2 + (-(c * d2)) * t = z3 at *
  generalize hz5 : a + b * z1 = z5 at *
  field_simp

theorem rule15_complexCoefficients_fractional_real : rule15_complexCoefficients.HoldsF .real :=
  rule15_complexCoefficients_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real OrdCalc.real

theorem rule15_complexCoefficients_fractional_complex : rule15_complexCoefficients.HoldsF .complex :=
  rule15_complexCoefficients_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex OrdCalc.complex

theorem rule21_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21_complexCoefficients.conditions rule21_complexCoefficients.body rule21_complexCoefficients.result rule21_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule21_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "p" = p,
      env "d2" = d2, env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, ⟨k2, hi1⟩, -, ⟨k3, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k2 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  have Hd : d1 ≠ 0 := by
    rintro rfl
    simp at *
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12, H13⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k2 H10 (by ring)
  have hz1 : d1 ^ (k2 - 1) = d1 ^ k2
      * d1⁻¹ := zpow_shift (n := k2) Hd 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination d1 * h)
  have hz2 : (c * x + 1) ^ (k2 - 1) = (c * x + 1) ^ k2 * (c
      * x + 1)⁻¹ := zpow_shift (n := k2) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (d1 + (c * d1) * x) ^ (k2 - 1) = d1 ^ k2 * d1⁻¹ * ((c * x + 1) ^ k2 * (c
      * x + 1)⁻¹) := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow, hz1, hz2]
  have hp2 := L.half_pow (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (d1 + (c
      * d1) * x) 2 * (d1 ^ k2 * d1⁻¹ * ((c * x + 1) ^ k2 * (c * x + 1)⁻¹))) (k2 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k2 H11 (by ring)
  have hz3 : (-1 : 𝕜) ^ (k2 - 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜)⁻¹ := zpow_shift (n := k2) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : d2 ≠ 0 := fun h => H6 (by linear_combination -c * h)
  have hz4 : d2 ^ (k2 - 1) = d2 ^ k2
      * d2⁻¹ := zpow_shift (n := k2) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn3 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination -d2 * h)
  have hz5 : (c * x - 1) ^ (k2 - 1) = (c * x - 1) ^ k2 * (c
      * x - 1)⁻¹ := zpow_shift (n := k2) hn3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (d2 + (-(c * d2)) * x) ^ (k2 - 1) = (-1 : 𝕜) ^ k2 * (-1 : 𝕜)⁻¹ * (d2 ^ k2 * d2⁻¹)
      * ((c * x - 1) ^ k2 * (c * x - 1)⁻¹) := by
    rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow, hz3,
        hz4, hz5]
  have hp3 := L.half_pow (v := d2 + (-(c * d2))
      * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (d2 + (-(c * d2)) * x) 2 * ((-1 : 𝕜) ^ k2
      * (-1 : 𝕜)⁻¹ * (d2 ^ k2 * d2⁻¹) * ((c * x - 1) ^ k2 * (c * x - 1)⁻¹))) (k2 - 1) H11
      (by push_cast; ring) (by rw [hb2])
  have hn4 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp4 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hp5 := L.int_pow (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := d1 ^ k2
      * (c * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp6 := L.int_pow (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2) k2 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn5 : I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := by
    rw [show I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2)) * x) 2 = I.root (d2 + (-(c
        * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne hr2 (L.pow.ne_zero _ _ H11))) ((L.root_ne hr1 (L.pow.ne_zero _ _ H10)))
  refine ⟨⟨⟨⟨H12, hp4.1⟩, ⟨hr1, hr2⟩, hn5⟩, ⟨hp1.1, hp5.1⟩, hp6.1⟩, ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k2 with hsg | hsg
  · rw [hsg]
    have hq_1 : I.root (d2 + (-(c * d2)) * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + (c * d1) * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := Hd
    have hn6 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn7 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn9 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := Hd
    have hx3 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        ((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2
            * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d1 + (c * d1) * x) 2 / (d1 * d2
            * I.root (d2 + (-(c * d2)) * x) 2 * (c * x - 1) * (c * x + 1)))
            * hq_1 + (-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c
            * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1) / (d1 * I.root (d2 + (-(c
            * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 * (c * x + 1))) * hq_2
  · rw [hsg]
    have hq_1 : I.root (d2 + (-(c * d2)) * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + (c * d1) * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := Hd
    have hn6 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn7 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn9 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := Hd
    have hx3 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        (-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2
            * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d1 + (c * d1) * x) 2 / (d1 * d2
            * I.root (d2 + (-(c * d2)) * x) 2 * (c * x - 1) * (c * x + 1))))
            * hq_1 + (-(-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c
            * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1) / (d1 * I.root (d2 + (-(c
            * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 * (c * x + 1)))) * hq_2

theorem rule21_complexCoefficients_fractional_real : rule21_complexCoefficients.HoldsF .real := rule21_complexCoefficients_linear Laws.real

theorem rule21_complexCoefficients_fractional_complex : rule21_complexCoefficients.HoldsF .complex := rule21_complexCoefficients_linear Laws.complex

end OSR.Rubi.S7_2_5
