module

public import OSR.HeadSemantics
public import OSR.Rubi.C1.S1_1_3_2.Stated6
public import OSR.Toolkit.BinomialFractionGoals
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: results that are a finite sum over the roots of `a + b x^n` -/

namespace OSR.Rubi.S1_1_3_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule35_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · refine (L.lt_intCast 0 j' ?_).le
      rwa [Int.cast_zero, ← hj']
    · have : (j' : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hj', hm]; simp
      exact (Int.cast_injective this).ge
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = (l : 𝕜) := by rw [hj']; simp
  obtain ⟨M, rfl⟩ := L.odd_nat hi hn
  have hl : l < 2 * M + 1 := by
    have := L.lt_intCast l (2 * M + 1 : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u ((l : 𝕜) + 1) = u ^ (l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u ((l : 𝕜) + 1) := fun u hu => by
    simpa using dN u (l + 1) hu
  simp only [pN, p1] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_relation (Nat.succ_ne_zero _) a0 s0 (N := 2 * M + 1) hrel
  have q0 : -1 * r ≠ 0 := mul_ne_zero (by norm_num) r0
  have R := odd_result (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := l) hl r0 (pow_ne_zero _ s0)
    (by exact hrel) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (l : 𝕜) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k l := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((l : 𝕜) + 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k (l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine goal_add_sum hS M (fun k => (r * c k l - s * c k (l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · have hs := pow_ne_zero (l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d1 _ q0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads, Heads.finiteSum], fun E hE =>
    rule35_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [rule35.heads]) _ rfl)⟩

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads, Heads.finiteSum], fun E hE =>
    rule35_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [rule35.heads]) _ rfl)⟩

theorem listRule112_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" listRule112.conditions listRule112.body listRule112.result listRule112.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule112, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · refine (L.lt_intCast 0 j' ?_).le
      rwa [Int.cast_zero, ← hj']
    · have : (j' : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hj', hm]; simp
      exact (Int.cast_injective this).ge
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = (l : 𝕜) := by rw [hj']; simp
  obtain ⟨M, rfl⟩ := L.odd_nat hi hn
  have hl : l < 2 * M + 1 := by
    have := L.lt_intCast l (2 * M + 1 : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u ((l : 𝕜) + 1) = u ^ (l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u ((l : 𝕜) + 1) := fun u hu => by
    simpa using dN u (l + 1) hu
  simp only [pN, p1] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_relation (Nat.succ_ne_zero _) a0 s0 (N := 2 * M + 1) hrel
  have q0 : -1 * r ≠ 0 := mul_ne_zero (by norm_num) r0
  have R := odd_result (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := l) hl r0 (pow_ne_zero _ s0)
    (by exact hrel) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (l : 𝕜) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k l := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((l : 𝕜) + 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k (l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine goal_add_sum hS M (fun k => (r * c k l - s * c k (l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · have hs := pow_ne_zero (l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d1 _ q0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem listRule112_v2fractional_real : CRule.HoldsFX listRule112.heads listRule112 .real :=
  ⟨by simp [Supported, listRule112.heads, Heads.finiteSum], fun E hE =>
    listRule112_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [listRule112.heads]) _ rfl)⟩

theorem listRule112_v2fractional_complex : CRule.HoldsFX listRule112.heads listRule112 .complex :=
  ⟨by simp [Supported, listRule112.heads, Heads.finiteSum], fun E hE =>
    listRule112_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [listRule112.heads]) _ rfl)⟩

theorem rule36_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule36, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · refine (L.lt_intCast 0 j' ?_).le
      rwa [Int.cast_zero, ← hj']
    · have : (j' : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hj', hm]; simp
      exact (Int.cast_injective this).ge
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = (l : 𝕜) := by rw [hj']; simp
  obtain ⟨M, rfl⟩ := L.odd_nat hi hn
  have hl : l < 2 * M + 1 := by
    have := L.lt_intCast l (2 * M + 1 : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u ((l : 𝕜) + 1) = u ^ (l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u ((l : 𝕜) + 1) := fun u hu => by
    simpa using dN u (l + 1) hu
  simp only [pN, p1] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_relation (Nat.succ_ne_zero _) (mul_ne_zero (by norm_num) a0) s0 (N := 2 * M + 1) (a' := -1 * a) hrel
  have q0 : -1 * r ≠ 0 := mul_ne_zero (by norm_num) r0
  have R := odd_result_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := l) hl r0 (pow_ne_zero _ s0)
    (by rw [hrel]; ring) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (l : 𝕜) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k l := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((l : 𝕜) + 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k (l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine goal_sub_sum hS M (fun k => (r * c k l + s * c k (l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · have hs := pow_ne_zero (l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d1 _ q0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads, Heads.finiteSum], fun E hE =>
    rule36_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [rule36.heads]) _ rfl)⟩

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads, Heads.finiteSum], fun E hE =>
    rule36_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [rule36.heads]) _ rfl)⟩

theorem listRule113_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" listRule113.conditions listRule113.body listRule113.result listRule113.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule113, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · refine (L.lt_intCast 0 j' ?_).le
      rwa [Int.cast_zero, ← hj']
    · have : (j' : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hj', hm]; simp
      exact (Int.cast_injective this).ge
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = (l : 𝕜) := by rw [hj']; simp
  obtain ⟨M, rfl⟩ := L.odd_nat hi hn
  have hl : l < 2 * M + 1 := by
    have := L.lt_intCast l (2 * M + 1 : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u ((l : 𝕜) + 1) = u ^ (l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u ((l : 𝕜) + 1) := fun u hu => by
    simpa using dN u (l + 1) hu
  simp only [pN, p1] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_relation (Nat.succ_ne_zero _) (mul_ne_zero (by norm_num) a0) s0 (N := 2 * M + 1) (a' := -1 * a) hrel
  have q0 : -1 * r ≠ 0 := mul_ne_zero (by norm_num) r0
  have R := odd_result_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := l) hl r0 (pow_ne_zero _ s0)
    (by rw [hrel]; ring) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (l : 𝕜) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k l := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((l : 𝕜) + 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k (l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine goal_sub_sum hS M (fun k => (r * c k l + s * c k (l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · have hs := pow_ne_zero (l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d1 _ q0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem listRule113_v2fractional_real : CRule.HoldsFX listRule113.heads listRule113 .real :=
  ⟨by simp [Supported, listRule113.heads, Heads.finiteSum], fun E hE =>
    listRule113_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [listRule113.heads]) _ rfl)⟩

theorem listRule113_v2fractional_complex : CRule.HoldsFX listRule113.heads listRule113 .complex :=
  ⟨by simp [Supported, listRule113.heads, Heads.finiteSum], fun E hE =>
    listRule113_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [listRule113.heads]) _ rfl)⟩

theorem rule37_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hm2 : m = ((2 * j' : ℤ) : 𝕜) := by
    push_cast; rw [← hj']; field_simp
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · have := L.lt_intCast 0 (2 * j') (by rwa [Int.cast_zero, ← hm2])
      omega
    · have : ((2 * j' : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hm2, hm]; simp
      have := Int.cast_injective this
      omega
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = ((2 * l : ℕ) : 𝕜) := by rw [hm2]; push_cast; rfl
  obtain ⟨M, rfl⟩ := L.twice_odd_nat hi hn
  have hl : 2 * l < 2 * (2 * M + 1) := by
    have := L.lt_intCast (2 * l : ℕ) (2 * (2 * M + 1) : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 1) = u ^ (2 * l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 1) := fun u hu => by
    simpa using dN u (2 * l + 1) hu
  have p2 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 2) = u ^ (2 * l + 2) := fun u => by rw [← pN]; push_cast; rfl
  have d2 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 2) := fun u hu => by
    simpa using dN u (2 * l + 2) hu
  have half : ((2 * l : ℕ) : 𝕜) * 2⁻¹ = l := by push_cast; field_simp
  simp only [half, pN, p1, p2] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_relation (Nat.succ_ne_zero _) a0 s0 (N := 2 * (2 * M + 1)) hrel
  have R := even_result_pos (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := l) (by omega) r0 (pow_ne_zero _ s0)
    (by exact hrel) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((2 * l : ℕ) : 𝕜) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (((2 * l : ℕ) : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine goal_add_sum hS M (fun k => (r * c k (2 * l) - s * c k (2 * l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r * c k (2 * l) + s * c k (2 * l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · have hs := pow_ne_zero (2 * l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d2 _ r0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads, Heads.finiteSum], fun E hE =>
    rule37_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [rule37.heads]) _ rfl)⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads, Heads.finiteSum], fun E hE =>
    rule37_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [rule37.heads]) _ rfl)⟩

theorem listRule114_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" listRule114.conditions listRule114.body listRule114.result listRule114.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule114, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hm2 : m = ((2 * j' : ℤ) : 𝕜) := by
    push_cast; rw [← hj']; field_simp
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · have := L.lt_intCast 0 (2 * j') (by rwa [Int.cast_zero, ← hm2])
      omega
    · have : ((2 * j' : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hm2, hm]; simp
      have := Int.cast_injective this
      omega
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = ((2 * l : ℕ) : 𝕜) := by rw [hm2]; push_cast; rfl
  obtain ⟨M, rfl⟩ := L.twice_odd_nat hi hn
  have hl : 2 * l < 2 * (2 * M + 1) := by
    have := L.lt_intCast (2 * l : ℕ) (2 * (2 * M + 1) : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 1) = u ^ (2 * l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 1) := fun u hu => by
    simpa using dN u (2 * l + 1) hu
  have p2 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 2) = u ^ (2 * l + 2) := fun u => by rw [← pN]; push_cast; rfl
  have d2 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 2) := fun u hu => by
    simpa using dN u (2 * l + 2) hu
  have half : ((2 * l : ℕ) : 𝕜) * 2⁻¹ = l := by push_cast; field_simp
  simp only [half, pN, p1, p2] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_relation (Nat.succ_ne_zero _) a0 s0 (N := 2 * (2 * M + 1)) hrel
  have R := even_result_pos (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := l) (by omega) r0 (pow_ne_zero _ s0)
    (by exact hrel) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((2 * l : ℕ) : 𝕜) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (((2 * l : ℕ) : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine goal_add_sum hS M (fun k => (r * c k (2 * l) - s * c k (2 * l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r * c k (2 * l) + s * c k (2 * l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · have hs := pow_ne_zero (2 * l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d2 _ r0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem listRule114_v2fractional_real : CRule.HoldsFX listRule114.heads listRule114 .real :=
  ⟨by simp [Supported, listRule114.heads, Heads.finiteSum], fun E hE =>
    listRule114_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [listRule114.heads]) _ rfl)⟩

theorem listRule114_v2fractional_complex : CRule.HoldsFX listRule114.heads listRule114 .complex :=
  ⟨by simp [Supported, listRule114.heads, Heads.finiteSum], fun E hE =>
    listRule114_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [listRule114.heads]) _ rfl)⟩

theorem rule38_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule38, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hm2 : m = ((2 * j' : ℤ) : 𝕜) := by
    push_cast; rw [← hj']; field_simp
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · have := L.lt_intCast 0 (2 * j') (by rwa [Int.cast_zero, ← hm2])
      omega
    · have : ((2 * j' : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hm2, hm]; simp
      have := Int.cast_injective this
      omega
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = ((2 * l : ℕ) : 𝕜) := by rw [hm2]; push_cast; rfl
  obtain ⟨M, rfl⟩ := L.twice_odd_nat hi hn
  have hl : 2 * l < 2 * (2 * M + 1) := by
    have := L.lt_intCast (2 * l : ℕ) (2 * (2 * M + 1) : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 1) = u ^ (2 * l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 1) := fun u hu => by
    simpa using dN u (2 * l + 1) hu
  have p2 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 2) = u ^ (2 * l + 2) := fun u => by rw [← pN]; push_cast; rfl
  have d2 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 2) := fun u hu => by
    simpa using dN u (2 * l + 2) hu
  have half : ((2 * l : ℕ) : 𝕜) * 2⁻¹ = l := by push_cast; field_simp
  simp only [half, pN, p1, p2] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_relation (Nat.succ_ne_zero _) (mul_ne_zero (by norm_num) a0) s0 (N := 2 * (2 * M + 1)) (a' := -1 * a) hrel
  have R := even_result_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := l) (by omega) r0 (pow_ne_zero _ s0)
    (by rw [hrel]; ring) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * (k + 1)) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * ((2 * l : ℕ) : 𝕜) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * (((2 * l : ℕ) : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine goal_add_sum hS M (fun k => (r * c k (2 * l) - s * c k (2 * l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r * c k (2 * l) + s * c k (2 * l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · have hs := pow_ne_zero (2 * l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d2 _ r0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads, Heads.finiteSum], fun E hE =>
    rule38_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [rule38.heads]) _ rfl)⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads, Heads.finiteSum], fun E hE =>
    rule38_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [rule38.heads]) _ rfl)⟩

theorem listRule115_linear [CharZero 𝕜] (L : PolyLaws I P) (C : CosSums I)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" listRule115.conditions listRule115.body listRule115.result listRule115.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule115, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hm2 : m = ((2 * j' : ℤ) : 𝕜) := by
    push_cast; rw [← hj']; field_simp
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · have := L.lt_intCast 0 (2 * j') (by rwa [Int.cast_zero, ← hm2])
      omega
    · have : ((2 * j' : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hm2, hm]; simp
      have := Int.cast_injective this
      omega
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = ((2 * l : ℕ) : 𝕜) := by rw [hm2]; push_cast; rfl
  obtain ⟨M, rfl⟩ := L.twice_odd_nat hi hn
  have hl : 2 * l < 2 * (2 * M + 1) := by
    have := L.lt_intCast (2 * l : ℕ) (2 * (2 * M + 1) : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 1) = u ^ (2 * l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 1) := fun u hu => by
    simpa using dN u (2 * l + 1) hu
  have p2 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 2) = u ^ (2 * l + 2) := fun u => by rw [← pN]; push_cast; rfl
  have d2 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 2) := fun u hu => by
    simpa using dN u (2 * l + 2) hu
  have half : ((2 * l : ℕ) : 𝕜) * 2⁻¹ = l := by push_cast; field_simp
  simp only [half, pN, p1, p2] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_relation (Nat.succ_ne_zero _) (mul_ne_zero (by norm_num) a0) s0 (N := 2 * (2 * M + 1)) (a' := -1 * a) hrel
  have R := even_result_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := l) (by omega) r0 (pow_ne_zero _ s0)
    (by rw [hrel]; ring) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * (k + 1)) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * ((2 * l : ℕ) : 𝕜) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * (((2 * l : ℕ) : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine goal_add_sum hS M (fun k => (r * c k (2 * l) - s * c k (2 * l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r * c k (2 * l) + s * c k (2 * l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · have hs := pow_ne_zero (2 * l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d2 _ r0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem listRule115_v2fractional_real : CRule.HoldsFX listRule115.heads listRule115 .real :=
  ⟨by simp [Supported, listRule115.heads, Heads.finiteSum], fun E hE =>
    listRule115_linear (.realWith E) (.real E) (hE Heads.finiteSum (by simp [listRule115.heads]) _ rfl)⟩

theorem listRule115_v2fractional_complex : CRule.HoldsFX listRule115.heads listRule115 .complex :=
  ⟨by simp [Supported, listRule115.heads, Heads.finiteSum], fun E hE =>
    listRule115_linear (.complexWith E) (.complex E) (hE Heads.finiteSum (by simp [listRule115.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_2
