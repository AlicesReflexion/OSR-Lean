module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSRTest.Calculus
public import OSR.Toolkit.DefinedCondition

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_7

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.7 #18: splitting into two integrals. -/
theorem r1227c18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule18.conditions
      rule18.body rule18.result
      rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hk1 := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬B * d + A * e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + c * x ^ 4) 2 = 0 ∨ P.powDefined (I.root (a + c * x ^ 4) 2)
    (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : c * d ^ 2 + -(a * e ^ 2) = w1 at *
  generalize hw2 : B * d + A * e = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rule18_fractional_real : rule18.HoldsF .real :=
  r1227c18_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  r1227c18_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

end

end OSR.Rubi.S1_2_2_7

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : c = a * e ^ 2 / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hn2 : I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2
      * x ^ 4) 2 ≠ 0 := fun h => H10 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H9, hn2⟩, H9, H10⟩, ⟨mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5),
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)⟩, ?_⟩
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => H10 (by linear_combination I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 * h)
  have hn5 : d + e * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_linear Laws.real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_linear Laws.complex

theorem rule8_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : c = a * e ^ 2 / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hn2 : I.root (a + a * e ^ 2 / d ^ 2
      * x ^ 4) 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H8, hn2⟩, H8, H9⟩, ⟨mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5),
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)⟩, ?_⟩
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 * h)
  have hn5 : d + e * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_linear Laws.real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_linear Laws.complex

theorem rule22_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H8, hn1⟩, H8, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule22_fractional_real : rule22.HoldsF .real := rule22_linear Laws.real

theorem rule22_fractional_complex : rule22.HoldsF .complex := rule22_linear Laws.complex

theorem rule11_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨Hg1, H1, H2, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H11 (by linear_combination (d + e * x ^ 2) * h)
  have hn3 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn4 : 4 * a * (a * e ^ 2 - b * d * e + c * d ^ 2) ≠ 0 := by
    rw [show 4 * a * (a * e ^ 2 - b * d * e + c * d ^ 2) = 4 * a * (a * e ^ 2 - b * d * e + c
        * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn3)
  have hn5 : 2 * a * e - b * d - d * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn4 (by
    linear_combination (2 * a * e - b * d + d * I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + d ^ 2
        * L.root_sq _ ((L.root_of_pos _ Hg1).1))
  have hn6 : 2 * a * e + -1 * d * (b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨H10, hn1⟩, (L.root_of_pos _ Hg1).1, H10, H11⟩, ⟨⟨(L.root_of_pos _ Hg1).1,
      (L.root_of_pos _ Hg1).1, hn6⟩, (L.root_of_pos _ Hg1).1, hn6⟩, ?_⟩
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H11 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  generalize eD1 : 2 * a * e + -1 * d * (b + X2) = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_linear Laws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_linear Laws.complex

/-- RUBI 1.2.2.7 #30, with a e - d √(-a c) ≠ 0. -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_7_r30_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["A", "B", "d", "e", "a", "c"]
  conditions := [.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "B") (.int 2)))) (.int 0),
    .rat (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)))) (.int 0)]
  priority := 202587
  description := "RUBI 1.2.2.7 #30"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:30" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#30"

theorem rule12_nondegenerate_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule12_nondegenerate.conditions rule12_nondegenerate.body rule12_nondegenerate.result rule12_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨hs, -, -, -, -, -, -, -, -, -, -, h0⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h2
  have h5 := (L.root_of_pos _ hs).1
  refine ⟨⟨⟨h1, h4⟩, h5, h1, h2⟩, ⟨⟨h5, h5, h0⟩, h5, h0⟩, ?_⟩
  generalize I.root (-1 * a * c) 2 = s at *
  generalize I.root (a + c * x ^ 4) 2 = X at *
  generalize eA : d + e * x ^ 2 = A' at *
  generalize eB : a * e + -1 * d * s = B' at *
  field_simp
  subst eA eB
  ring

theorem rule12_nondegenerate_fractional_real : rule12_nondegenerate.HoldsF .real := rule12_nondegenerate_linear NearLaws.real

theorem rule12_nondegenerate_fractional_complex : rule12_nondegenerate.HoldsF .complex := rule12_nondegenerate_linear NearLaws.complex

end

end OSR.Rubi.S1_2_2_7

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi.S1_2_2_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule21_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  refine ⟨⟨⟨h1, hs⟩, h1, h2⟩, ⟨hc, hc⟩, ?_⟩
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  field_simp
  ring

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_linear Laws.real

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_linear Laws.complex

theorem rule17_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  refine ⟨⟨⟨h1, hs⟩, h1, h2⟩, ⟨hc, hc⟩, ?_⟩
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  field_simp
  ring

theorem rule17_fractional_real : rule17.HoldsF .real := rule17_linear Laws.real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_linear Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule19_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule19, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + b * x ^ 2 + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ =>
    rule19_linear (Laws.realWith E)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun E _ =>
    rule19_linear (Laws.complexWith E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule20_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule20, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ =>
    rule20_linear (Laws.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ =>
    rule20_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_2_2_7
