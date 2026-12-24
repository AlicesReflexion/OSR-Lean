module

public import OSR.HeadSemantics
public import OSR.Rubi.C1.S1_1_3_1.Stated6
public import OSR.Toolkit.BinomialFractionGoals
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: results that are a finite sum over the roots of `a + b x^n` -/

namespace OSR.Rubi.S1_1_3_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule8_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.odd_nat hi hn
  simp only [pN] at hF hrel ⊢
  have R := odd_result (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := 0) (by omega) r0 (by simp)
    (by exact hrel) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine goal_add_sum hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.finiteSum], fun E hE =>
    rule8_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [rule8.heads]) _ rfl)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.finiteSum], fun E hE =>
    rule8_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [rule8.heads]) _ rfl)⟩

theorem listRule67_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" listRule67.conditions listRule67.body listRule67.result listRule67.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule67, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.odd_nat hi hn
  simp only [pN] at hF hrel ⊢
  have R := odd_result (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := 0) (by omega) r0 (by simp)
    (by exact hrel) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine goal_add_sum hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem listRule67_v2fractional_real : CRule.HoldsFX listRule67.heads listRule67 .real :=
  ⟨by simp [Supported, listRule67.heads, Heads.finiteSum], fun E hE =>
    listRule67_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [listRule67.heads]) _ rfl)⟩

theorem listRule67_v2fractional_complex : CRule.HoldsFX listRule67.heads listRule67 .complex :=
  ⟨by simp [Supported, listRule67.heads, Heads.finiteSum], fun E hE =>
    listRule67_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [listRule67.heads]) _ rfl)⟩

theorem rule9_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.odd_nat hi hn
  simp only [pN] at hF hrel ⊢
  have R := odd_result_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := 0) (by omega) r0 (by simp)
    (by rw [hrel]; ring) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine goal_add_sum hS M (fun k => (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.finiteSum], fun E hE =>
    rule9_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [rule9.heads]) _ rfl)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.finiteSum], fun E hE =>
    rule9_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [rule9.heads]) _ rfl)⟩

theorem listRule68_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" listRule68.conditions listRule68.body listRule68.result listRule68.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule68, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.odd_nat hi hn
  simp only [pN] at hF hrel ⊢
  have R := odd_result_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := 0) (by omega) r0 (by simp)
    (by rw [hrel]; ring) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine goal_add_sum hS M (fun k => (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem listRule68_v2fractional_real : CRule.HoldsFX listRule68.heads listRule68 .real :=
  ⟨by simp [Supported, listRule68.heads, Heads.finiteSum], fun E hE =>
    listRule68_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [listRule68.heads]) _ rfl)⟩

theorem listRule68_v2fractional_complex : CRule.HoldsFX listRule68.heads listRule68 .complex :=
  ⟨by simp [Supported, listRule68.heads, Heads.finiteSum], fun E hE =>
    listRule68_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [listRule68.heads]) _ rfl)⟩

theorem rule10_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.twice_odd_nat hi hn
  simp only [pN] at hF hrel ⊢
  have R := even_result_pos (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := 0) (by omega) r0 (by simp)
    (by exact hrel) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine goal_add_sum hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads, Heads.finiteSum], fun E hE =>
    rule10_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [rule10.heads]) _ rfl)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.finiteSum], fun E hE =>
    rule10_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [rule10.heads]) _ rfl)⟩

theorem listRule69_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" listRule69.conditions listRule69.body listRule69.result listRule69.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.twice_odd_nat hi hn
  simp only [pN] at hF hrel ⊢
  have R := even_result_pos (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := 0) (by omega) r0 (by simp)
    (by exact hrel) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine goal_add_sum hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem listRule69_v2fractional_real : CRule.HoldsFX listRule69.heads listRule69 .real :=
  ⟨by simp [Supported, listRule69.heads, Heads.finiteSum], fun E hE =>
    listRule69_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [listRule69.heads]) _ rfl)⟩

theorem listRule69_v2fractional_complex : CRule.HoldsFX listRule69.heads listRule69 .complex :=
  ⟨by simp [Supported, listRule69.heads, Heads.finiteSum], fun E hE =>
    listRule69_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [listRule69.heads]) _ rfl)⟩

theorem rule11_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.twice_odd_nat hi hn
  simp only [pN] at hF hrel ⊢
  have R := even_result_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := 0) (by omega) r0 (by simp)
    (by rw [hrel]; ring) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * (k + 1)) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine goal_add_sum hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads, Heads.finiteSum], fun E hE =>
    rule11_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [rule11.heads]) _ rfl)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads, Heads.finiteSum], fun E hE =>
    rule11_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [rule11.heads]) _ rfl)⟩

theorem listRule70_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" listRule70.conditions listRule70.body listRule70.result listRule70.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule70, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.twice_odd_nat hi hn
  simp only [pN] at hF hrel ⊢
  have R := even_result_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := 0) (by omega) r0 (by simp)
    (by rw [hrel]; ring) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * (k + 1)) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine goal_add_sum hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem listRule70_v2fractional_real : CRule.HoldsFX listRule70.heads listRule70 .real :=
  ⟨by simp [Supported, listRule70.heads, Heads.finiteSum], fun E hE =>
    listRule70_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [listRule70.heads]) _ rfl)⟩

theorem listRule70_v2fractional_complex : CRule.HoldsFX listRule70.heads listRule70 .complex :=
  ⟨by simp [Supported, listRule70.heads, Heads.finiteSum], fun E hE =>
    listRule70_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [listRule70.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_1
