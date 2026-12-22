module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_4_3.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_3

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open Calculus

/-- RUBI 1.4.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 12 (OSR legacy ID). -/
def rule12_source : CRule := { rule12 with
  id := "integration.source_1_4_3_r12"
  legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:12"
  priority := 102580
  description := "RUBI 1.4.3, source rule 12 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:12"
    "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#12" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := OSR.Rubi.S1_4_3.rule12.conditions ++
    [.ne (.var "h") (.int 0), .ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule18_miscellaneous_fractional_real : rule18_miscellaneous.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule18_miscellaneous_fractional_complex : rule18_miscellaneous.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S1_4_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_4_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_miscellaneous_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27_miscellaneous.conditions rule27_miscellaneous.body rule27_miscellaneous.result rule27_miscellaneous.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27_miscellaneous, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "w0" = w0, env "w1" = w1, env "w2" = w2, env "m" = m, env "u0" = u0,
      env "u1" = u1, env "f" = f, env "j" = j, env "k" = k, env "v0" = v0, env "v1" = v1,
      env "v2" = v2, env "n" = n at *
  obtain ⟨hq1, H1, H2, -, H3, -, H4, H5, H6, H7⟩ := hc
  have hn1 : -(f ^ 2 * k ^ 2) ≠ 0 := by
    rw [show -(f ^ 2 * k ^ 2) = (-1) * f ^ 2 * k ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _ H6)
  obtain rfl : v2 = -u1 ^ 2 / -(f ^ 2 * k ^ 2) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := u0 + u1 * x + f * j + f * k * I.root (v0 + v1 * x + -u1 ^ 2 / -(f ^ 2
      * k ^ 2) * x ^ 2) 2) (e := n) (r := P.pow (u0 + u1 * x + f * (j + k * I.root (v0 + v1
      * x + -u1 ^ 2 / -(f ^ 2 * k ^ 2) * x ^ 2) 2)) n) 1 0 H10 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H8, H9, hp1.1⟩

theorem rule27_miscellaneous_fractional_real : rule27_miscellaneous.HoldsF .real := rule27_miscellaneous_linear Laws.real

theorem rule27_miscellaneous_fractional_complex : rule27_miscellaneous.HoldsF .complex := rule27_miscellaneous_linear Laws.complex

theorem rule1_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule1.conditions rule1.body rule1.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule1, Conds, CondVal, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "f" = f, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = c * f ^ 2 / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  refine (eventually_ne_zero_linear (0) (b := 1) (by norm_num) x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule1_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions (away rule1.body rule1.excluded) rule1.result rule1.integrals := by
  refine L.linear_near rule1.excluded (by decide) fun env hc x hN => ?_
  simp only [rule1, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "f" = f, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = c * f ^ 2 / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, Hx⟩ := hF
  refine ⟨⟨⟨H7, Hx⟩, H8, Hx⟩, ⟨mul_ne_zero (H3) (H1), mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hr1 : c * f ^ 2 / e ^ 2 + b * x ≠ 0 := L.radicand_linear (a := c
      * f ^ 2 / e ^ 2) (b := b) (f := fun y => c * f ^ 2 / e ^ 2 + b * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨H, _⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hx1 : I.root (c * f ^ 2 / e ^ 2 + b * x) 2 ≠ 0 := (L.root_ne H7 hr1)
  have hr2 : c + d * x ≠ 0 := L.radicand_linear (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨_, H⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H6
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H8 hr2)
  have hn2 : c ≠ 0 := fun h => H1 (by
    rw [show b * c + -1 * (c * f ^ 2 / e ^ 2) * d = c * ((b * e ^ 2 - d
        * f ^ 2) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hs1 : e ^ 2 * I.root (c * f ^ 2 / e ^ 2 + b * x) 2 ^ 2 = b * e ^ 2 * x + c * f ^ 2 := by
    rw [L.root_sq _ H7]; field_simp; ring
  have hn3 : (e ^ 2 * x) ≠ 0 := by
    rw [show (e ^ 2 * x) = x * e ^ 2 by ring]
    exact mul_ne_zero (Hx) (pow_ne_zero _ H3)
  have hd1 : (e ^ 2 * x) ≠ 0 := hn3
  have hs2 := L.root_sq _ H8
  generalize I.root (c * f ^ 2 / e ^ 2 + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  obtain rfl : b = (-(c * f ^ 2) + e ^ 2 * X1 ^ 2) / (e ^ 2
      * x) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H4).1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-((-(d * x) + X2 ^ 2) * f ^ 2) + e ^ 2 * X1 ^ 2) / (e ^ 2 * x) * (-(d
      * x) + X2 ^ 2) + -1 * ((-(d * x) + X2 ^ 2) * f ^ 2 / e ^ 2) * d = D1 at *
  generalize eD2 : e * X1 + f * X2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => ⟨rule1_isolated (NearLaws.realWith E),
      rule1_linear (NearLaws.realWith E)⟩⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => ⟨rule1_isolated (NearLaws.complexWith E),
      rule1_linear (NearLaws.complexWith E)⟩⟩

theorem rule2_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "f" = f, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : b = d * f ^ 2 / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  refine ⟨⟨H7, H8⟩, ⟨mul_ne_zero (H3) (H1), mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hs1 : e ^ 2 * I.root (a + d * f ^ 2 / e ^ 2 * x) 2 ^ 2 = a * e ^ 2 + d * f ^ 2 * x := by
    rw [L.root_sq _ H7]; field_simp
  have hn2 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hd1 : e ^ 2 ≠ 0 := hn2
  have hs2 := L.root_sq _ H8
  generalize I.root (a + d * f ^ 2 / e ^ 2 * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  obtain rfl : a = (-(d * f ^ 2 * x) + e ^ 2
      * X1 ^ 2) / e ^ 2 := (eq_div_iff hd1).2 (by linear_combination -hs1)
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : d * f ^ 2 / e ^ 2 * (-(d * x) + X2 ^ 2) + -1 * ((-(d * f ^ 2 * x) + e ^ 2
      * X1 ^ 2) / e ^ 2) * d = D1 at *
  generalize eD2 : e * X1 + f * X2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_linear Laws.real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_linear Laws.complex

theorem rule3_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule3.conditions rule3.body rule3.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule3, Conds, CondVal, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "f" = f, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : b * e ^ 2 - d * f ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : b * e ^ 2 - d * f ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine (eventually_ne_zero_linear (a * e ^ 2 - c * f ^ 2) (b := b * e ^ 2 - d
      * f ^ 2) hn2 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule3_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions (away rule3.body rule3.excluded) rule3.result rule3.integrals := by
  refine L.linear_near rule3.excluded (by decide) fun env hc x hN => ?_
  simp only [rule3, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "f" = f, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, Hx⟩ := hF
  refine ⟨⟨⟨H8, Hx⟩, H9, Hx⟩, ?_⟩
  have hr1 : a + b * x ≠ 0 := L.radicand_linear (a := a) (b := b) (f := fun y => a + b * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨H, _⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H5
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne H8 hr1)
  have hr2 : c + d * x ≠ 0 := L.radicand_linear (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨_, H⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H7
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H9 hr2)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  obtain rfl : a = -(b * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(b * x) + X1 ^ 2) * e ^ 2 + -1 * (-(d * x) + X2 ^ 2) * f ^ 2 + (b
      * e ^ 2 + -1 * d * f ^ 2) * x = D1 at *
  generalize eD2 : e * X1 + f * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ => ⟨rule3_isolated (NearLaws.realWith E),
      rule3_linear (NearLaws.realWith E)⟩⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun E _ => ⟨rule3_isolated (NearLaws.complexWith E),
      rule3_linear (NearLaws.complexWith E)⟩⟩

/-- Integrate the release rule as printed under its source conditions., with a ≠ 0. -/
def rule4_nondegenerate : CRule where
  id := "integration.release4173_1_4_3_r4_nondegenerate"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "p")))) (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "x") (.var "n")))), ("I2",
      (.app2 .mul (.var "u") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.int (2)))))]
  conditions := [.eq (.var "p") (.app2 .mul (.int (2)) (.var "n")),
      .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)),
    .ne (.var "u") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "a") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p", "u"]
  priority := 2591
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem rule4_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4_nondegenerate.conditions rule4_nondegenerate.body rule4_nondegenerate.result rule4_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "d" = d, env "n" = n, env "c" = c, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨rfl, hq1, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : c ^ 2 ≠ 0 := by
    rw [show c ^ 2 = c ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : b = d ^ 2 / c ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H9 H10 ⊢
  refine ⟨⟨H7, hp1.1, H9⟩, ⟨mul_ne_zero (H6) (H2), mul_ne_zero (H6) (H4)⟩, ?_⟩
  have hq_1 : c ^ 2 * I.root (a + d ^ 2 / c ^ 2 * P.pow x n ^ 2) 2 ^ 2 = P.pow x n ^ 2
      * d ^ 2 + a * c ^ 2 := by
    rw [L.root_sq _ H9]; field_simp; ring
  have hn2 : c ^ 2 ≠ 0 := by
    rw [show c ^ 2 = c ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn3 : -(a * c ^ 4) ≠ 0 := by
    rw [show -(a * c ^ 4) = (-1) * a * c ^ 4 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (pow_ne_zero _ H4)
  have hn4 : P.pow x n * d + c * I.root (a + d ^ 2 / c ^ 2
      * P.pow x n ^ 2) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -(c ^ 2 * (-(P.pow x n * d) + c * I.root (a + d ^ 2 / c ^ 2
        * P.pow x n ^ 2) 2)) * h + c ^ 2 * hq_1)
  generalize I.root (a + d ^ 2 / c ^ 2 * P.pow x n ^ 2) 2 = Y1 at *
  linear_combination (norm := (field_simp; ring))
      (u / (a * c ^ 2 * (P.pow x n * d + c * Y1))) * hq_1

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real := rule4_nondegenerate_linear Laws.real

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF .complex := rule4_nondegenerate_linear Laws.complex

theorem rule5_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule5.conditions rule5.body rule5.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule5, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "d" = d, env "n" = n, env "c" = c, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : b * c ^ 2 - d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : b * c ^ 2 - d ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : 2 * n ≠ 0 := by
    rw [show 2 * n = 2 * n by ring]
    exact mul_ne_zero (by norm_num) (H4)
  have hd : ∀ᶠ y in 𝓝 x, P.powDefined y (2 * n) := hN.mono fun y hy => by
    obtain ⟨_, ⟨_, H, _⟩, _⟩ := hy
    exact H
  have hp := hd.self_of_nhds
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      L.eventually_ne_zero_pow (a * c ^ 2) (b := b * c ^ 2 - d ^ 2) hn2 hn3 hp] with y hy h
  exact ⟨hy, fun h0 => h (by linear_combination h0)⟩

theorem rule5_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions (away rule5.body rule5.excluded) rule5.result rule5.integrals := by
  refine L.linear_near rule5.excluded (by decide) fun env hc x hN => ?_
  simp only [rule5, Away, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "d" = d, env "n" = n, env "c" = c, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H7, ⟨H8, H9, H10⟩, H11⟩, _, Hx⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift₂ (v := x) (e := m + n) (r := P.pow x m * P.pow x n) 1 1 0 H7 H8
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2] at H10 H11 Hx ⊢
  refine ⟨⟨⟨hp2.1, hp1.1, Hx⟩, ⟨H7, hp1.1, H10⟩, hp1.1, Hx⟩, ?_⟩
  have hx1 : P.pow x m ≠ 0 := (L.pow_ne H7)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hs1 := L.root_sq _ H10
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.root (a + b * X2 ^ 2) 2 = X3 at *
  obtain rfl : a = -(X2 ^ 2 * b) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(X2 ^ 2 * b) + X3 ^ 2) * c ^ 2 + (b * c ^ 2 + -1 * d ^ 2) * X2 ^ 2 = D1 at *
  generalize eD2 : d * X2 + c * X3 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ => ⟨rule5_isolated (NearLaws.realWith E),
      rule5_linear (NearLaws.realWith E)⟩⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads], fun E _ => ⟨rule5_isolated (NearLaws.complexWith E),
      rule5_linear (NearLaws.complexWith E)⟩⟩

theorem rule11_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule11.conditions rule11.body rule11.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule11, Conds, CondVal, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : -b ≠ 0 := fun h => H2 (by linear_combination -h)
  refine (eventually_ne_zero_linear (a) (b := -b) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule11_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions (away rule11.body rule11.excluded) rule11.result rule11.integrals := by
  refine L.linear_near rule11.excluded (by decide) fun env hc x hN => ?_
  simp only [rule11, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, Hx⟩ := hF
  have hr1 : c + d * x ^ 2 ≠ 0 := L.radicand_pow (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨H, _⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hr2 : e + f * x ^ 2 ≠ 0 := L.radicand_pow (a := e) (b := f) 1 (f := fun y => e + f * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨⟨_, H⟩, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H5 H6
  have hn1 : -a + b * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : a + b * x ≠ 0 := fun h => H9 (by linear_combination (I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2) * h)
  have hn3 : (a ^ 2 + -1 * b ^ 2 * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f
      * x ^ 2) 2 ≠ 0 := by
    rw [show (a ^ 2 + -1 * b ^ 2 * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = (-1) * I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (-a + b * x)
        * (a + b * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne H7 hr1))) ((L.root_ne H8 hr2))) (hn1)) (hn2)
  refine ⟨⟨⟨⟨H7, H8⟩, hn3⟩, ⟨H7, H8⟩, hn3⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hr1)
  have hx2 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne H8 hr2)
  have hn4 : a ^ 2 + -1 * b ^ 2 * x ^ 2 ≠ 0 := by
    rw [show a ^ 2 + -1 * b ^ 2 * x ^ 2 = (-1) * (-a + b * x) * (a + b * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn5 : a + b * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : a + b * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ => ⟨rule11_isolated (NearLaws.realWith E),
      rule11_linear (NearLaws.realWith E)⟩⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ => ⟨rule11_isolated (NearLaws.complexWith E),
      rule11_linear (NearLaws.complexWith E)⟩⟩

theorem rule13_miscellaneous_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13_miscellaneous.conditions rule13_miscellaneous.body rule13_miscellaneous.result rule13_miscellaneous.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule13_miscellaneous, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "m" = m, env "u0" = u0, env "u1" = u1, env "f" = f,
      env "j" = j, env "k" = k, env "v0" = v0, env "v1" = v1, env "v2" = v2, env "n" = n at *
  obtain ⟨hq1, H1, H2, -, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : -(f ^ 2 * h ^ 2 * k ^ 2) ≠ 0 := by
    rw [show -(f ^ 2 * h ^ 2 * k ^ 2) = (-1) * f ^ 2 * h ^ 2 * k ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _ H3)) (pow_ne_zero _ H6)
  obtain rfl : v0 = (f ^ 2 * g ^ 2 * k ^ 2 * v2 - f ^ 2 * g * h * k ^ 2 * v1 - f ^ 2 * h ^ 2
      * j ^ 2 + 2 * f * g * h * j * u1 - 2 * f * h ^ 2 * j * u0 - g ^ 2 * u1 ^ 2 + 2 * g * h * u0
      * u1 - h ^ 2 * u0 ^ 2) / -(f ^ 2 * h ^ 2
      * k ^ 2) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := u0 + u1 * x + f * j + f * k * I.root ((f ^ 2 * g ^ 2 * k ^ 2
      * v2 - f ^ 2 * g * h * k ^ 2 * v1 - f ^ 2 * h ^ 2 * j ^ 2 + 2 * f * g * h * j * u1 - 2 * f
      * h ^ 2 * j * u0 - g ^ 2 * u1 ^ 2 + 2 * g * h * u0 * u1 - h ^ 2 * u0 ^ 2) / -(f ^ 2 * h ^ 2
      * k ^ 2) + v1 * x + v2 * x ^ 2) 2) (e := n) (r := P.pow (u0 + u1 * x + f * (j + k
      * I.root ((f ^ 2 * g ^ 2 * k ^ 2 * v2 - f ^ 2 * g * h * k ^ 2 * v1 - f ^ 2 * h ^ 2
      * j ^ 2 + 2 * f * g * h * j * u1 - 2 * f * h ^ 2 * j * u0 - g ^ 2 * u1 ^ 2 + 2 * g * h * u0
      * u1 - h ^ 2 * u0 ^ 2) / -(f ^ 2 * h ^ 2 * k ^ 2) + v1 * x + v2
      * x ^ 2) 2)) n) 1 0 H10 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H8, H9, hp1.1⟩

theorem rule13_miscellaneous_fractional_real : rule13_miscellaneous.HoldsF .real := rule13_miscellaneous_linear Laws.real

theorem rule13_miscellaneous_fractional_complex : rule13_miscellaneous.HoldsF .complex := rule13_miscellaneous_linear Laws.complex

end

end OSR.Rubi.S1_4_3
