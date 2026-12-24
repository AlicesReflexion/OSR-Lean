module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_2_1_2_r39 with NeQ[Multiply[e, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0]; NeQ[Multiply[Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked) -/
def listRule39_nondegenerate_superseded : CRule where
  id := "integration.rubi_1_2_1_2_r39_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0),
    .ne (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 9022
  description := "rubi_1_2_1_2_r39 with NeQ[Multiply[e, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0]; NeQ[Multiply[Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:39" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#39"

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

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

end

section

open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

theorem rubi1212r48_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (S : SplitsPower I P) :
    AntiderivRecHoldsF I P "x" listRule48.conditions listRule48.body
      listRule48.result
      listRule48.integrals := by
  intro env hcs t hF
  simp [listRule48, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, he, hd, hpa, hpd⟩ := hcs
  have key : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + p) ∧
      P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
      P.pow (d + e * x) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * x) p =
        P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p := by
    refine (hF.1.and hF.2).mono fun x hx => ?_
    by_cases hp : ∃ n : ℤ, p = n
    · obtain ⟨n, rfl⟩ := hp
      have hu := K.ne_zero _ _ hx.1
      have huv := K.ne_zero _ _ hx.2
      have hf := binomial_factor h0 hd he x
      have hv : a * d⁻¹ + c * e⁻¹ * x ≠ 0 := fun h => huv (by rw [hf, h, mul_zero])
      refine ⟨K.shift_defined _ _ n hx.1, K.int_defined _ n hv, ?_⟩
      rw [K.pow_add_int _ _ n hu, hf, K.pow_int, K.pow_int, mul_zpow]
      ring
    · have hp' : ¬ ∃ n, I.toInt? p = some n := fun ⟨n, hn⟩ => hp ⟨n, (I.toInt?_eq _ _).1 hn⟩
      exact S a c d e m p x h0 (hpa.resolve_left hp') (hpd.resolve_left hp') he hp hx.1 hx.2
  refine ⟨⟨key.mono fun x h => h.1, ?_, key.mono fun x h => h.2.1⟩, fun Φ hΦ => ?_⟩
  · tauto
  · rwa [key.self_of_nhds.2.2] at hΦ

theorem listRule48_fractional_real : listRule48.HoldsF .real :=
  rubi1212r48_holdsF Interp.real PowerExt.real PowerCalc.real splitsPower_real

theorem listRule48_fractional_complex : listRule48.HoldsF .complex :=
  rubi1212r48_holdsF Interp.complex PowerExt.complex PowerCalc.complex splitsPower_complex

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

end OSR.Rubi.S1_2_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule28_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule28.conditions listRule28.body listRule28.result listRule28.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule28, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, -, ⟨k1, rfl⟩, -, -, -, -, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : d ^ (2 * k1) = (d ^ k1) ^ 2 := zpow_shift (n := k1) H3 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := d) (e := 2 * (k1 : 𝕜)) (r := (d ^ k1) ^ 2) (2 * k1) (H3)
      (by push_cast; ring) (hz1)
  have hz2 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := -(c * d ^ 2) / e ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * c ^ k1
      * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹) k1 (H6)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 = (-1 : 𝕜) * c * d ^ (2 : ℤ) * e ^ (-2 : ℤ) by (field_simp),
          mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d, ← zpow_mul e,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1, hz2])
  have hn2 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e
        * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hb1 : (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) ^ k1 = c ^ k1 * (-d + e * x) ^ k1 * (d + e
      * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * (-d + e * x) * (d + e * x)
        * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2]
  have hp4 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (c ^ k1
      * (-d + e * x) ^ k1 * (d + e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d + -1 * e * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hp5 := L.int_pow (v := d + -1 * e * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (-d + e
      * x) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show d + -1 * e * x = (-1 : 𝕜) * (-d + e * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hn4 : (-1 : 𝕜) ^ k1 * c ^ k1 * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show (-1 : 𝕜) ^ k1 * c ^ k1 * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹ = ((-1 : 𝕜) ^ k1 * c ^ k1
        * (d ^ k1) ^ 2) / ((e ^ k1) ^ 2) by (generalize e ^ k1 = X6 at *; generalize c ^ k1 = X5 at *; generalize (-1 : 𝕜) ^ k1 = X4 at *; generalize d ^ k1 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (zpow_ne_zero k1 H3))) (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨hp4.1, hp5.1, mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 hn2))⟩,
      ⟨hp2.1, hp3.1, hn4⟩, ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
    have hx5 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X1 at *
    generalize (d + e * x) ^ k1 = X2 at *
    generalize d ^ k1 = X3 at *
    generalize c ^ k1 = X5 at *
    generalize e ^ k1 = X6 at *
    generalize (-d + e * x) ^ k1 = X7 at *
    field_simp
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
    have hx5 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X1 at *
    generalize (d + e * x) ^ k1 = X2 at *
    generalize d ^ k1 = X3 at *
    generalize c ^ k1 = X5 at *
    generalize e ^ k1 = X6 at *
    generalize (-d + e * x) ^ k1 = X7 at *
    field_simp

theorem listRule28_fractional_real : listRule28.HoldsF .real := listRule28_linear Laws.real

theorem listRule28_fractional_complex : listRule28.HoldsF .complex := listRule28_linear Laws.complex

end

end OSR.Rubi.S1_2_1_2
