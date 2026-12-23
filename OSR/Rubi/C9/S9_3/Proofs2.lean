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
public import OSR.Rubi.C9.S9_3.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_3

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

end OSR.Rubi.S9_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 9.3 #51 of the release, with a^2 ≠ b^2 c or 2 m ≠ n, where a x^m ≠ b Sqrt[c x^n]. -/
def rule51_nondegenerate : CRule where
  id := "integration.release4173_9_3_r51_nondegenerate"
  legacyId := rule51.legacyId
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2))))) (.pow (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "m")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n", "u"]
  conditions := [.or (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "c"))) (.int 0))
      (.ne (.app2 .mul (.int 2) (.var "m")) (.var "n"))]
  excluded := [(.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2))))]
  priority := rule51.priority + 1
  description := "RUBI 9.3 #51 of the release, with a^2 ≠ b^2 c or 2 m ≠ n, where a x^m ≠ b Sqrt[c x^n]"
  provenance := { rule51.provenance with method := .derived }

/-- The heads `rule51_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule51_nondegenerate.heads : List OSR.HeadSem := []

/-- `a^2 x^(2 m) - b^2 c x^n` has isolated zeros if `a^2 ≠ b^2 c` or `2 m ≠ n`. -/
theorem rule51_denominator [CharZero 𝕜] (L : NearLaws I P) {a b c m n x : 𝕜} (ha : a ≠ 0 ∨ b ^ 2 * c ≠ 0)
    (hK : a ^ 2 + -1 * b ^ 2 * c ≠ 0 ∨ 2 * m ≠ n) (hm : ∀ᶠ y in 𝓝 x, P.powDefined y m)
    (hn : ∀ᶠ y in 𝓝 x, P.powDefined y n) :
    ∀ᶠ y in 𝓝[≠] x, a ^ 2 * P.pow y m ^ 2 - b ^ 2 * c * P.pow y n ≠ 0 := by
  have hp : ∀ y, P.powDefined y m → P.powDefined y n → P.powDefined y (2 * m - n) ∧
      P.pow y m ^ 2 = P.pow y (2 * m - n) * P.pow y n := fun y h1 h2 => by
    have p1 := L.alg.combo L.pow 2 (-1) 0 (2 * m - n) h1 h2 (by push_cast; ring)
    have h3 := L.pow_ne h2
    refine ⟨p1.1, ?_⟩
    rw [p1.2, zpow_zero, zpow_neg_one, zpow_ofNat]
    field_simp
  have key : ∀ᶠ y in 𝓝[≠] x, a ^ 2 * P.pow y (2 * m - n) - b ^ 2 * c ≠ 0 := by
    by_cases h : 2 * m - n = 0
    · refine Eventually.of_forall fun y => ?_
      rw [h, show P.pow y 0 = 1 by simpa using L.pow.pow_int y 0]
      exact fun h0 => hK.elim (· (by linear_combination h0)) (· (by linear_combination h))
    · by_cases ha0 : a = 0
      · subst ha0
        exact Eventually.of_forall fun y h0 => ha.elim (· rfl) (· (by linear_combination -h0))
      filter_upwards [L.eventually_ne_zero_pow (-(b ^ 2 * c)) (pow_ne_zero 2 ha0) h
        (hp x hm.self_of_nhds hn.self_of_nhds).1] with y hy h0
      exact hy (by linear_combination h0)
  filter_upwards [key, hm.filter_mono nhdsWithin_le_nhds, hn.filter_mono nhdsWithin_le_nhds]
    with y h1 h2 h3 h0
  exact mul_ne_zero h1 (L.pow_ne h3) (by rw [← h0, (hp y h2 h3).2]; ring)

theorem rule51_nondegenerate_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule51_nondegenerate.conditions rule51_nondegenerate.body
      rule51_nondegenerate.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule51_nondegenerate, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "a" = a, env "m" = m, env "b" = b, env "c" = c, env "n" = n at *
  have ha : a ≠ 0 ∨ b ^ 2 * c ≠ 0 := by
    by_contra! h
    obtain ⟨⟨-, -, h4⟩, h5⟩ := hN.self_of_nhds
    refine h5 ?_
    rw [h.1, zero_mul, zero_add]
    refine (pow_eq_zero_iff two_ne_zero).1 ?_
    rw [mul_pow, L.root_sq _ h4, ← mul_assoc, h.2, zero_mul]
  filter_upwards [hN.filter_mono nhdsWithin_le_nhds, rule51_denominator L ha hc
    (hN.mono fun _ h => h.1.1) (hN.mono fun _ h => h.1.2.1)] with y hy h1
  obtain ⟨⟨h2, h3, h4⟩, -⟩ := hy
  have h5 := L.root_sq _ h4
  refine ⟨⟨h2, h3, h4⟩, fun h0 => h1 ?_⟩
  linear_combination (a * P.pow y m + b * I.root (c * P.pow y n) 2) * h0 + b ^ 2 * h5

theorem rule51_nondegenerate_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule51_nondegenerate.conditions
      (away rule51_nondegenerate.body rule51_nondegenerate.excluded) rule51_nondegenerate.result
      rule51_nondegenerate.integrals := by
  refine L.linear_near rule51_nondegenerate.excluded (by decide) fun env hc x hN => ?_
  simp only [rule51_nondegenerate, Away, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "a" = a, env "m" = m, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, -, h5⟩ := hN.self_of_nhds
  have h6 := L.root_sq _ h3
  have p1 := L.alg.combo L.pow 2 0 0 (2 * m) h1 h1 (by push_cast; ring)
  rw [p1.2, zpow_zero, zpow_zero, mul_one, mul_one, zpow_ofNat]
  have e1 : a ^ 2 * P.pow x m ^ 2 + -1 * b ^ 2 * c * P.pow x n =
      (a * P.pow x m + b * I.root (c * P.pow x n) 2) *
        (a * P.pow x m + -1 * b * I.root (c * P.pow x n) 2) := by
    linear_combination b ^ 2 * h6
  rw [e1]
  refine ⟨⟨⟨h1, h2, h3⟩, ⟨p1.1, h2⟩, mul_ne_zero h4 h5⟩, ?_⟩
  generalize a * P.pow x m + b * I.root (c * P.pow x n) 2 = A at *
  generalize a * P.pow x m + -1 * b * I.root (c * P.pow x n) 2 = B at *
  field_simp

theorem rule51_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule51_nondegenerate.heads rule51_nondegenerate .real :=
  ⟨by simp [Supported, rule51_nondegenerate.heads], fun E _ =>
    ⟨rule51_nondegenerate_isolated (NearLaws.realWith E),
      rule51_nondegenerate_linear (NearLaws.realWith E)⟩⟩

theorem rule51_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule51_nondegenerate.heads rule51_nondegenerate .complex :=
  ⟨by simp [Supported, rule51_nondegenerate.heads], fun E _ =>
    ⟨rule51_nondegenerate_isolated (NearLaws.complexWith E),
      rule51_nondegenerate_linear (NearLaws.complexWith E)⟩⟩

end

end OSR.Rubi.S9_3
