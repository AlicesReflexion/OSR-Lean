module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_9.Stated4
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_9

end OSR.Rubi.S1_1_2_9

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 1.1.2.9 #107, with -a c ≥ 0. -/
def rule25_nondegenerate : CRule where
  id := "integration.rubi_1_1_2_9_r107_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:107"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .int (.var "m"),
    .int (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 200847
  description := "RUBI 1.1.2.9 #107"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:107" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m#107"

/-- The heads `rule25_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule25_nondegenerate.heads : List OSR.HeadSem := rule25.heads

theorem rule25_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25_nondegenerate.conditions rule25_nondegenerate.body rule25_nondegenerate.result rule25_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := f + g * x) (e := (k3 : 𝕜)) (r := (f + g
      * x) ^ k3) k3 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := a + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp4 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H6)
      (by ring) (rfl)
  have hq_1 : I.root (-1 * a * c) 2 ^ 2 = -(a * c) := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; ring
  have hn1 : c * (a + c * x ^ 2) ≠ 0 := by
    rw [show c * (a + c * x ^ 2) = c * (a + c * x ^ 2) by ring]
    exact mul_ne_zero (H6) ((L.pow.ne_zero _ _ H9))
  have hn2 : c * x - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x + I.root (-1 * a * c) 2) * h + 1 * hq_1)
  have hn3 : -1 * I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.int_pow (v := -1 * I.root (-1 * a * c) 2 + c * x) (e := (k1 : 𝕜)) (r := (c
      * x - I.root (-1 * a * c) 2) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show -1 * I.root (-1 * a * c) 2 + c * x = (c * x - I.root (-1 * a * c) 2) by ring, ])
  have hn4 : c * x + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x - I.root (-1 * a * c) 2) * h + 1 * hq_1)
  have hn5 : I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hp6 := L.int_pow (v := I.root (-1 * a * c) 2 + c * x) (e := (k1 : 𝕜)) (r := (c
      * x + I.root (-1 * a * c) 2) ^ k1) k1 (hn5)
      (by ring) (by
      rw [show I.root (-1 * a * c) 2 + c * x = (c * x + I.root (-1 * a * c) 2) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, (L.root_of_nonneg _ Hg1), hp5.1⟩, (L.root_of_nonneg _ Hg1), hp6.1⟩,
      ⟨hp4.1, (zpow_ne_zero k1 H6)⟩, ?_⟩
  have hq_2 : c * (a + c * x ^ 2) = 1 * ((c * x - I.root (-1 * a * c) 2) * (c * x + I.root (-1
      * a * c) 2)) := by
    linear_combination 1 * hq_1
  have hb1 : (c) ^ k1 = c ^ k1 := by
    rw [show c = c by ring, ]
  have hz1 : (a + c * x ^ 2) ^ k1 = (c * x - I.root (-1 * a * c) 2) ^ k1 * (c * x + I.root (-1
      * a * c) 2) ^ k1 * 1 * (c ^ k1)⁻¹ := by
    rw [zpow_split hq_2 H6, hb1, one_zpow]
  rw [hz1]
  ring

theorem rule25_nondegenerate_v2fractional_real : CRule.HoldsFX rule25_nondegenerate.heads rule25_nondegenerate .real :=
  ⟨by simp [Supported, rule25_nondegenerate.heads, rule25.heads],
      fun E _ => rule25_nondegenerate_linear (Laws.realWith E)⟩

theorem rule25_nondegenerate_v2fractional_complex : CRule.HoldsFX rule25_nondegenerate.heads rule25_nondegenerate .complex :=
  ⟨by simp [Supported, rule25_nondegenerate.heads, rule25.heads],
      fun E _ => rule25_nondegenerate_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_1_2_9
