module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_8.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_8

end OSR.Rubi.S1_2_2_8

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule20_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule20.conditions rule20.body rule20.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule20, Conds, CondVal, Dom, val, evalF, DefinedF, evalArgsF, DefinedArgsF,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨-, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hn1 : -e ≠ 0 := fun h => H6 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule20_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions (away rule20.body rule20.excluded) rule20.result rule20.integrals := by
  refine L.linear_near rule20.excluded (by decide) fun env hc x hN => ?_
  simp only [rule20, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨-, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, Hx⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H8 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.half_pow (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H8
      (by push_cast; ring) (by rw [hb1])
  simp only [hp1.2]
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H9)
  refine ⟨⟨⟨⟨H7, hp1.1⟩, hn2⟩, ⟨H7, hp1.1⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize I.ext.fn "Px" [x] = X3 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ],
      fun E _ => ⟨rule20_isolated (NearLaws.realWith E), rule20_linear (NearLaws.realWith E)⟩⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ],
      fun E _ => ⟨rule20_isolated (NearLaws.complexWith E), rule20_linear (NearLaws.complexWith E)⟩⟩

theorem rule21_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule21.conditions rule21.body rule21.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule21, Conds, CondVal, Dom, val, evalF, DefinedF, evalArgsF, DefinedArgsF,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨-, ⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hn1 : -e ≠ 0 := fun h => H5 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule21_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions (away rule21.body rule21.excluded) rule21.result rule21.integrals := by
  refine L.linear_near rule21.excluded (by decide) fun env hc x hN => ?_
  simp only [rule21, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨-, ⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, Hx⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H7 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.half_pow (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb1])
  simp only [hp1.2]
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H8)
  refine ⟨⟨⟨⟨H6, hp1.1⟩, hn2⟩, ⟨H6, hp1.1⟩, hn2⟩, ?_⟩
  have hx1 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize I.ext.fn "Px" [x] = X3 at *
  generalize eD1 : a + c * x ^ 4 = D1 at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ],
      fun E _ => ⟨rule21_isolated (NearLaws.realWith E), rule21_linear (NearLaws.realWith E)⟩⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ],
      fun E _ => ⟨rule21_isolated (NearLaws.complexWith E), rule21_linear (NearLaws.complexWith E)⟩⟩

theorem rule7_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, hD⟩, h4⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have r := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => d + e * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C d + .C e * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := q + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨s1, x, trivial⟩, r.1⟩, p1.1⟩, h4⟩, ?_⟩
  linear_combination P.pow (d + e * x) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p * r.2

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule7_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule7.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule7.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule7.heads]) _ rfl) (hE Heads.identity (by simp [rule7.heads]) _ rfl)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule7_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule7.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule7.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule7.heads]) _ rfl) (hE Heads.identity (by simp [rule7.heads]) _ rfl)⟩

theorem rule8_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, hD⟩, h4⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have r := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => d + e * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C d + .C e * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := q + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨s1, x, trivial⟩, r.1⟩, p1.1⟩, h4⟩, ?_⟩
  linear_combination P.pow (d + e * x) q * P.pow (a + c * x ^ 4) p * r.2

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule8_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule8.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule8.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule8.heads]) _ rfl) (hE Heads.identity (by simp [rule8.heads]) _ rfl)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule8_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule8.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule8.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule8.heads]) _ rfl) (hE Heads.identity (by simp [rule8.heads]) _ rfl)⟩

theorem rule9_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_ofNat,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, h4⟩, hD⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have r := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => a + b * v ^ 2 + c * v ^ 4, fun v => (∃ n : ℤ,
      some 2 = some n ∧ (n < 0 → ¬v = 0)) ∧ ∃ n : ℤ, some 4 = some n ∧ (n < 0 → ¬v = 0)⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C a + .C b * .X ^ 2 + .C c * .X ^ 4, fun v => ⟨⟨pow_dom 2 v,
        pow_dom 4 v⟩, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := p + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨s1, x, ⟨pow_dom 2 x, pow_dom 4 x⟩⟩, r.1⟩, h4⟩, p1.1⟩, ?_⟩
  linear_combination P.pow (d + e * x) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p * r.2

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule9_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule9.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule9.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule9.heads]) _ rfl) (hE Heads.identity (by simp [rule9.heads]) _ rfl)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule9_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule9.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule9.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule9.heads]) _ rfl) (hE Heads.identity (by simp [rule9.heads]) _ rfl)⟩

theorem rule10_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_ofNat,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, h4⟩, hD⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have r := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => a + c * v ^ 4, fun v => ∃ n : ℤ,
      some 4 = some n ∧ (n < 0 → ¬v = 0)⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C a + .C c * .X ^ 4, fun v => ⟨pow_dom 4 v, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := p + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨s1, x, pow_dom 4 x⟩, r.1⟩, h4⟩, p1.1⟩, ?_⟩
  linear_combination P.pow (d + e * x) q * P.pow (a + c * x ^ 4) p * r.2

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule10_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule10.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule10.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule10.heads]) _ rfl) (hE Heads.identity (by simp [rule10.heads]) _ rfl)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule10_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule10.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule10.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule10.heads]) _ rfl) (hE Heads.identity (by simp [rule10.heads]) _ rfl)⟩

theorem rule11_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_two hC hf (natDegree_lt L hX 2 (by rw [Nat.cast_ofNat]; exact h2)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, d2, and_true]
  rw [hv]
  have h5 := L.pow.ne_zero _ _ h3
  have p1 := L.shift (e := q + -1 * 1) 1 (-1) h3 rfl (by push_cast; ring) rfl
  refine ⟨⟨p1.1, h4⟩, ?_⟩
  rw [p1.2, zpow_one, zpow_neg_one]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  generalize P.pow (d + e * x) q = X
  generalize I.root _ 2 = Y
  generalize eA : d + e * x = A at *
  field_simp
  subst eA
  ring

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule11_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule11.heads]) _ rfl) (hE Heads.coefficient (by simp [rule11.heads]) _ rfl) (hE Heads.exponent (by simp [rule11.heads]) _ rfl)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule11_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule11.heads]) _ rfl) (hE Heads.coefficient (by simp [rule11.heads]) _ rfl) (hE Heads.exponent (by simp [rule11.heads]) _ rfl)⟩

theorem rule12_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_two hC hf (natDegree_lt L hX 2 (by rw [Nat.cast_ofNat]; exact h2)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, d2, and_true]
  rw [hv]
  have h5 := L.pow.ne_zero _ _ h3
  have p1 := L.shift (e := q + -1 * 1) 1 (-1) h3 rfl (by push_cast; ring) rfl
  refine ⟨⟨p1.1, h4⟩, ?_⟩
  rw [p1.2, zpow_one, zpow_neg_one]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  generalize P.pow (d + e * x) q = X
  generalize I.root _ 2 = Y
  generalize eA : d + e * x = A at *
  field_simp
  subst eA
  ring

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule12_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule12.heads]) _ rfl) (hE Heads.coefficient (by simp [rule12.heads]) _ rfl) (hE Heads.exponent (by simp [rule12.heads]) _ rfl)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule12_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule12.heads]) _ rfl) (hE Heads.coefficient (by simp [rule12.heads]) _ rfl) (hE Heads.exponent (by simp [rule12.heads]) _ rfl)⟩

theorem rule18_isolated [CharZero 𝕜] (L : PolyLaws I P) :
    ExcludedIsolatedF I P "x" rule18.conditions rule18.body rule18.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule18, Conds, CondVal, Dom, val, evalF, DefinedF, condF_pred, evalBodies, evalFns,
    eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF, DefinedArgsF,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨-, -, -, -, -, he, -⟩ := hc
  filter_upwards [eventually_ne_zero_linear d (b := -1 * e)
    (mul_ne_zero (neg_ne_zero.2 one_ne_zero) he) x] with y hy using hy

theorem rule18_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule18.conditions
      (away rule18.body rule18.excluded) rule18.result rule18.integrals := by
  refine L.linear_near rule18.excluded (by decide) fun env hc x hN => ?_
  simp only [rule18, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, hR, hD⟩, h3⟩ := hN.self_of_nhds
  obtain ⟨h4, h5⟩ := mul_ne_zero_iff.1 hD
  have hf := (hP _ _).1 h1
  have hv := eval_three hC hf (natDegree_lt L hX 3 (by rw [Nat.cast_ofNat]; exact h2)) x
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hv d0 d1 d2 d3
  have h6 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = (d + e * x) * (d + -1 * e * x) := by ring
  have h7 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := h6 ▸ mul_ne_zero h4 h3
  simp only [s1, d0, d1, d2, d3, true_and, and_true]
  rw [hv]
  refine ⟨⟨⟨hR, mul_ne_zero h7 h5⟩, hR, mul_ne_zero h7 h5⟩, ?_⟩
  rw [h6]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [3] = c3 at *
  generalize I.root _ 2 = Y at *
  generalize eA : d + e * x = A at *
  generalize eB : d + -1 * e * x = B at *
  field_simp
  subst eA eB
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    ⟨rule18_isolated (PolyLaws.realWith E),
      rule18_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule18.heads]) _ rfl) (hE Heads.coefficient (by simp [rule18.heads]) _ rfl) (hE Heads.exponent (by simp [rule18.heads]) _ rfl)⟩⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    ⟨rule18_isolated (PolyLaws.complexWith E),
      rule18_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule18.heads]) _ rfl) (hE Heads.coefficient (by simp [rule18.heads]) _ rfl) (hE Heads.exponent (by simp [rule18.heads]) _ rfl)⟩⟩

theorem rule19_isolated [CharZero 𝕜] (L : PolyLaws I P) :
    ExcludedIsolatedF I P "x" rule19.conditions rule19.body rule19.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule19, Conds, CondVal, Dom, val, evalF, DefinedF, condF_pred, evalBodies, evalFns,
    eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF, DefinedArgsF,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨-, -, -, -, -, he, -⟩ := hc
  filter_upwards [eventually_ne_zero_linear d (b := -1 * e)
    (mul_ne_zero (neg_ne_zero.2 one_ne_zero) he) x] with y hy using hy

theorem rule19_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      (away rule19.body rule19.excluded) rule19.result rule19.integrals := by
  refine L.linear_near rule19.excluded (by decide) fun env hc x hN => ?_
  simp only [rule19, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, hR, hD⟩, h3⟩ := hN.self_of_nhds
  obtain ⟨h4, h5⟩ := mul_ne_zero_iff.1 hD
  have hf := (hP _ _).1 h1
  have hv := eval_three hC hf (natDegree_lt L hX 3 (by rw [Nat.cast_ofNat]; exact h2)) x
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hv d0 d1 d2 d3
  have h6 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = (d + e * x) * (d + -1 * e * x) := by ring
  have h7 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := h6 ▸ mul_ne_zero h4 h3
  simp only [s1, d0, d1, d2, d3, true_and, and_true]
  rw [hv]
  refine ⟨⟨⟨hR, mul_ne_zero h7 h5⟩, hR, mul_ne_zero h7 h5⟩, ?_⟩
  rw [h6]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [3] = c3 at *
  generalize I.root _ 2 = Y at *
  generalize eA : d + e * x = A at *
  generalize eB : d + -1 * e * x = B at *
  field_simp
  subst eA eB
  ring

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    ⟨rule19_isolated (PolyLaws.realWith E),
      rule19_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule19.heads]) _ rfl) (hE Heads.coefficient (by simp [rule19.heads]) _ rfl) (hE Heads.exponent (by simp [rule19.heads]) _ rfl)⟩⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE =>
    ⟨rule19_isolated (PolyLaws.complexWith E),
      rule19_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule19.heads]) _ rfl) (hE Heads.coefficient (by simp [rule19.heads]) _ rfl) (hE Heads.exponent (by simp [rule19.heads]) _ rfl)⟩⟩

end

end OSR.Rubi.S1_2_2_8
