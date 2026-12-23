module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_4_3.Stated4
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_3

end OSR.Rubi.S1_4_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_4_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule60_isolated [CharZero 𝕜] (L : PolyLaws I P) :
    ExcludedIsolatedF I P "x" rule60.conditions rule60.body rule60.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule60, Conds, CondVal, Dom, val, evalF, DefinedF, evalArgsF, DefinedArgsF,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero]
    at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "nn" = nn, env "p" = p at *
  obtain ⟨-, -, -, -, -, -, -, hd, hn, -⟩ := hc
  have h1 := hN.mono fun _ h => h.1.1
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, L.eventually_ne_zero_pow c (b := -1 * d)
    (mul_ne_zero (neg_ne_zero.2 one_ne_zero) hd) hn h1.self_of_nhds] with y hy h2 using ⟨hy, h2⟩

theorem rule60_linear [CharZero 𝕜] (L : PolyLaws I P) :
    AntiderivRecHoldsF I P "x" rule60.conditions
      (away rule60.body rule60.excluded) rule60.result rule60.integrals := by
  refine L.linear_near rule60.excluded (by decide) fun env hc x hN => ?_
  simp only [rule60, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "nn" = nn, env "p" = p at *
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -, h4⟩ := hN.self_of_nhds
  have h5 := L.pow.ne_zero _ _ h2
  have p1 := L.alg.combo L.pow 2 0 0 (e := 2 * n) h1 h1 (by push_cast; ring)
  have e1 : P.pow x (2 * n) = P.pow x n ^ 2 := by
    rw [p1.2, zpow_zero, zpow_zero, mul_one, mul_one]
    exact zpow_ofNat _ 2
  rw [e1]
  generalize P.pow x n = X at *
  have e2 : c ^ 2 + -1 * d ^ 2 * X ^ 2 = (c + d * X) * (c + -1 * d * X) := by ring
  rw [e2]
  have p2 := L.int_pow (e := -1 * (k : 𝕜)) (-k) (mul_ne_zero h5 h4) (by push_cast; ring) rfl
  have p3 := L.int_pow (e := -1 * (k : 𝕜)) (-k) h4 (by push_cast; ring) rfl
  have p4 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have h6 := zpow_ne_zero (-k) h4
  have h7 := zpow_ne_zero k h5
  rw [p2.2, p3.2, p4.2, mul_zpow, zpow_neg (c + d * X)]
  refine ⟨⟨⟨⟨h1, p3.1⟩, h3⟩, ⟨p1.1, p2.1⟩, mul_ne_zero (inv_ne_zero h7) h6⟩, ?_⟩
  generalize (c + -1 * d * X) ^ (-k) = B at *
  generalize (c + d * X) ^ k = A at *
  field_simp

theorem rule60_v2fractional_real : CRule.HoldsFX rule60.heads rule60 .real :=
  ⟨by simp [Supported, rule60.heads], fun E _ =>
    ⟨rule60_isolated (PolyLaws.realWith E),
      rule60_linear (PolyLaws.realWith E)⟩⟩

theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex :=
  ⟨by simp [Supported, rule60.heads], fun E _ =>
    ⟨rule60_isolated (PolyLaws.complexWith E),
      rule60_linear (PolyLaws.complexWith E)⟩⟩

end

end OSR.Rubi.S1_4_3
