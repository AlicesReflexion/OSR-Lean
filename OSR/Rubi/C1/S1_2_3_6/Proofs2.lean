module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_6.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_6

end OSR.Rubi.S1_2_3_6

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  exact ⟨⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩, rfl⟩

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun E _ => rule2_linear (Laws.realWith E)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun E _ => rule2_linear (Laws.complexWith E)⟩

theorem rule25_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11, H12⟩ := hF
  exact ⟨⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11, H12⟩, rfl⟩

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads, Heads.polyQ], fun E _ => rule25_linear (Laws.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads, Heads.polyQ], fun E _ => rule25_linear (Laws.complexWith E)⟩

theorem listRule18_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule18.conditions listRule18.body listRule18.result listRule18.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule18, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, ⟨k1, hi1⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  exact ⟨⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩, rfl⟩

theorem listRule18_v2fractional_real : CRule.HoldsFX listRule18.heads listRule18 .real :=
  ⟨by simp [Supported, listRule18.heads, Heads.polyQ],
      fun E _ => listRule18_linear (Laws.realWith E)⟩

theorem listRule18_v2fractional_complex : CRule.HoldsFX listRule18.heads listRule18 .complex :=
  ⟨by simp [Supported, listRule18.heads, Heads.polyQ],
      fun E _ => listRule18_linear (Laws.complexWith E)⟩

/-- RUBI 1.2.3.6 #27, with b^2 - 4 a c ≥ 0. -/
def rule24_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_6_r27_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202989
  description := "RUBI 1.2.3.6 #27"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:27" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#27"

/-- The heads `rule24_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule24_nondegenerate.heads : List OSR.HeadSem := rule24.heads

theorem rule24_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions rule24_nondegenerate.body rule24_nondegenerate.result rule24_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule24_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, -, H1, H2, H3, H4, H5, H6, H7, Hg1⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H12 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨H8, H9⟩, ⟨(L.root_of_nonneg _ Hg1), H10⟩, hn4⟩, ⟨H8, H9⟩, ⟨(L.root_of_nonneg _ Hg1),
      H10⟩, hn6⟩, ⟨⟨(L.root_of_nonneg _ Hg1), (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩,
      (L.root_of_nonneg _ Hg1), (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ext.fn "Pq" [x] = X3 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X4 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X4 + 2 * c * X2 = D1 at *
  generalize eD2 : b + X4 + 2 * c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X4 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule24_nondegenerate_v2fractional_real : CRule.HoldsFX rule24_nondegenerate.heads rule24_nondegenerate .real :=
  ⟨by simp [Supported, rule24_nondegenerate.heads, rule24.heads, Heads.polyQ],
      fun E _ => rule24_nondegenerate_linear (Laws.realWith E)⟩

theorem rule24_nondegenerate_v2fractional_complex : CRule.HoldsFX rule24_nondegenerate.heads rule24_nondegenerate .complex :=
  ⟨by simp [Supported, rule24_nondegenerate.heads, rule24.heads, Heads.polyQ],
      fun E _ => rule24_nondegenerate_linear (Laws.complexWith E)⟩

theorem listRule8_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) :
    AntiderivRecHoldsF I P "x" listRule8.conditions listRule8.body listRule8.result listRule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨s1, h1⟩, ⟨-, h2⟩, hc0, -⟩ := hc
  obtain ⟨⟨hD, -⟩, h4⟩ := hF
  have r := quotient_mul_of_coeff hP hQ hC (g := ⟨fun v => v, fun _ => True⟩) h1 h2
    (fun _ => ⟨trivial, rfl⟩) x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, r.1⟩⟩, h4⟩, hc0, ?_⟩
  field_simp
  linear_combination P.pow (d * x) m * P.pow (a + b * P.pow x n + c * P.pow x (2 * n)) p * r.2

theorem listRule8_v2fractional_real : CRule.HoldsFX listRule8.heads listRule8 .real :=
  ⟨by simp [Supported, listRule8.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.coefficient],
      fun E hE => listRule8_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [listRule8.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [listRule8.heads]) _ rfl) (hE Heads.coefficient (by simp [listRule8.heads]) _ rfl)⟩

theorem listRule8_v2fractional_complex : CRule.HoldsFX listRule8.heads listRule8 .complex :=
  ⟨by simp [Supported, listRule8.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.coefficient],
      fun E hE => listRule8_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [listRule8.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [listRule8.heads]) _ rfl) (hE Heads.coefficient (by simp [listRule8.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_2_3_6
