module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_2.Stated5
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_2

end OSR.Rubi.S1_1_3_2

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule44_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule44, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, -, H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  exact ⟨H3, H4, H5⟩

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads], fun E _ => rule44_linear (Laws.realWith E)⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads], fun E _ => rule44_linear (Laws.complexWith E)⟩

theorem rule41_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k, hk⟩, -, ⟨j, rfl⟩, -, -, ⟨⟨-, hab⟩, hrt⟩, ⟨hs, hs0⟩, ha, hb, -⟩ := hc
  have hab0 : a * b⁻¹ ≠ 0 := fun h =>
    hrt (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ hab, h]))
  obtain ⟨h0, h1, h2⟩ := hF
  have hx := L.pow.ne_zero _ _ h1
  have h3 := L.root_pow _ 4⁻¹ hab hab0
  have h4 := L.pow_root h3 4 (by norm_num)
  have p1 := L.int_pow (v := x) (e := n * 4⁻¹) k hx hk rfl
  have p2 := L.int_pow (v := x) (e := n * 2⁻¹) (r := (x ^ k) ^ (2 : ℕ)) (k * 2) hx
    (by push_cast; linear_combination 2 * hk) (by rw [zpow_mul]; exact_mod_cast rfl)
  have p4 := L.int_pow (v := x) (e := n) (r := (x ^ k) ^ 4) (k * 4) hx
    (by push_cast; linear_combination 4 * hk) (by rw [zpow_mul]; exact_mod_cast rfl)
  have h5 := L.root_ofNat 2
  have h6 := L.root_sq _ h5
  have h7 := L.pow_ne h3
  have hq := L.root_ne h5 two_ne_zero
  have hy := zpow_ne_zero k hx
  have h8 : a = b * P.pow (a * b⁻¹) 4⁻¹ ^ 4 := by rw [h4]; field_simp
  have p5 := L.int_pow (v := x) (e := (j : 𝕜) + -1 * n * 4⁻¹) (r := x ^ j * (x ^ k)⁻¹) (j - k) hx
    (by push_cast; linear_combination -hk) (by rw [zpow_sub₀ hx, div_eq_mul_inv])
  have p6 := L.int_pow (v := x) (e := (j : 𝕜)) j hx rfl rfl
  rw [p4.2] at h2
  rw [p1.2, p2.2, p4.2, p5.2, p6.2]
  generalize I.ext.fn "s" [a, b] = s at *
  generalize P.pow (a * b⁻¹) 4⁻¹ = r at *
  generalize I.root 2 2 = q at *
  generalize x ^ k = y at *
  have key : ((s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2) *
      ((s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2) * b = s ^ 4 * (a + b * y ^ 4) := by
    linear_combination -b * (s * r) ^ 2 * (s * y) ^ 2 * h6 - s ^ 4 * h8
  have h9 := left_ne_zero_of_mul (key ▸ mul_ne_zero (pow_ne_zero 4 hs0) h2)
  obtain ⟨h10, h11⟩ := mul_ne_zero_iff.1 h9
  have hd := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hq) hb) (mul_ne_zero hs0 h7)
  refine ⟨⟨⟨p5.1, ⟨⟨⟨hs, hb, Or.inr h3⟩, ⟨⟨h5, hs, hb, Or.inr h3⟩, hs⟩, p1.1⟩, hs, p2.1⟩, h10⟩,
    p5.1, ⟨⟨⟨hs, hb, Or.inr h3⟩, ⟨⟨h5, hs, hb, Or.inr h3⟩, hs⟩, p1.1⟩, hs, p2.1⟩, h11⟩,
    ⟨⟨hs, ⟨h5, hs, hb, Or.inr h3⟩, hd⟩, hs, ⟨h5, hs, hb, Or.inr h3⟩, hd⟩, ?_⟩
  have e2 : a + b * y ^ 4 = ((s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2) *
      ((s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2) * b / s ^ 4 := by
    rw [key]; field_simp
  rw [e2]
  generalize eA : (s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2 = A at *
  generalize eB : (s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2 = B at *
  generalize x ^ j = z at *
  field_simp
  subst eA eB
  ring

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨by simp [Supported, rule41.heads], fun E _ => rule41_linear (NearLaws.realWith E)⟩

theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads], fun E _ => rule41_linear (NearLaws.complexWith E)⟩

/-- RUBI 1.1.3.2 #99, with b a^(-1) > 0. -/
def rule50_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_2_r99_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:99"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 4)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.pow (.var "x") (.int 4)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 201077
  description := "RUBI 1.1.3.2 #99"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:99" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#99"

/-- The heads `rule50_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule50_nondegenerate.heads : List OSR.HeadSem := rule50.heads

theorem rule50_nondegenerate_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule50_nondegenerate.conditions rule50_nondegenerate.body rule50_nondegenerate.result rule50_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule50_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨hs, hs0⟩, ha, -, -, hab⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow_of_pos (p := 3⁻¹) hab
  have h7 := L.pow_ne h3
  have hd : 2 * (I.ext.fn "s" [b, a] * P.pow (b * a⁻¹) 3⁻¹) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (mul_ne_zero hs0 h7))
  refine ⟨⟨⟨h1, h2⟩, ⟨⟨L.root_ofNat 3, hs⟩, hs, ha, Or.inr h3⟩, h1, h2⟩,
    ⟨⟨⟨L.root_ofNat 3, hs⟩, ⟨hs, ha, Or.inr h3⟩, hd⟩, ⟨hs, ha, Or.inr h3⟩, hd⟩, ?_⟩
  generalize I.ext.fn "s" [b, a] = s at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = r at *
  generalize I.root 3 2 = q at *
  generalize I.root (a + b * x ^ 6) 2 = X at *
  field_simp
  ring


theorem rule50_nondegenerate_v2fractional_real : CRule.HoldsFX rule50_nondegenerate.heads rule50_nondegenerate .real :=
  ⟨by simp [Supported, rule50_nondegenerate.heads, rule50.heads],
      fun E _ => rule50_nondegenerate_linear (NearLaws.realWith E)⟩

theorem rule50_nondegenerate_v2fractional_complex : CRule.HoldsFX rule50_nondegenerate.heads rule50_nondegenerate .complex :=
  ⟨by simp [Supported, rule50_nondegenerate.heads, rule50.heads],
      fun E _ => rule50_nondegenerate_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_1_3_2
