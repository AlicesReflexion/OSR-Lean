module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_5.Stated
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealPowers
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule82_v2fractional_real : CRule.HoldsFX rule82.heads rule82 .real :=
  ⟨by simp [Supported, rule82.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule82_v2fractional_complex : CRule.HoldsFX rule82.heads rule82 .complex :=
  ⟨by simp [Supported, rule82.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule85_v2fractional_real : CRule.HoldsFX rule85.heads rule85 .real :=
  ⟨by simp [Supported, rule85.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule85_v2fractional_complex : CRule.HoldsFX rule85.heads rule85 .complex :=
  ⟨by simp [Supported, rule85.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule79_nondegenerate : CRule := { rule79 with
  id := rule79.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0))] }

noncomputable def rule79_nondegenerate.heads : List OSR.HeadSem := rule79.heads

theorem rule79_nondegenerate_reduction (E : Ext ℝ) :
    AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x"
        rule79_nondegenerate.conditions
      rule79_nondegenerate.body rule79_nondegenerate.result rule79_nondegenerate.integrals := by
  refine (Laws.realWith E).reduction_const (by decide) (fun env hc x hF => ?_)
    fun env hc x y hx hy => ?_
  · simp only [rule79_nondegenerate, rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt] at hc hF ⊢
    obtain ⟨⟨hk, k, hk'⟩, ho⟩ := hc
    obtain ⟨hu, hv, h⟩ := hF
    simp only [hk, hu, hv, hk', true_and]
    obtain ⟨ha, d, d', -, e⟩ := h.const_rule k ho
    exact ⟨d, ⟨⟨.int_pow ha k, h.sub_int k⟩, d', d'.pow_ne⟩, by rw [mul_left_comm, e]⟩
  · simp only [rule79_nondegenerate, rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow, realWith_powDefined,
          realWith_lt] at hc hx hy ⊢
    obtain ⟨⟨hk, k, hk'⟩, ho⟩ := hc
    simp only [hk']
    rw [(hx.2.2.const_rule k ho).2.2.2.1, (hy.2.2.const_rule k ho).2.2.2.1]

theorem rule79_nondegenerate_v2fractional_real : CRule.HoldsFX rule79_nondegenerate.heads
    rule79_nondegenerate .real :=
  ⟨by
      simp [Supported, rule79_nondegenerate.heads, rule79.heads],
        fun E _ => rule79_nondegenerate_reduction E⟩

/-- The range of `rule79_nondegenerate` over ℝ: the formula holds for all functions exactly for
    these parameters,
provided the integrand has a value for some functions. -/
theorem rule79_nondegenerate_range (env : String → ℝ)
    (hv : ∃ (E : Ext ℝ) (x : ℝ), DefinedF (Interp.real.withExt E) (PowerExt.realWith E)
      (Function.update env "x" x) rule79_nondegenerate.body) :
    (∀ E : Ext ℝ, CondF (Interp.real.withExt E) (PowerExt.realWith E) env (.int (.fn "k" (.args
        [.var "p"]))) →
      AntiderivRecAt (Interp.real.withExt E) (PowerExt.realWith E) env rule79_nondegenerate.body
          rule79_nondegenerate.result rule79_nondegenerate.integrals) ↔
        (∃ i : ℤ, env "p" = i) ∨ 0 < env "a" := by
  constructor
  · intro h
    obtain ⟨E, x, hx⟩ := hv
    have hx := ((Laws.realWith E).read _ _).2.1 hx
    simp only [rule79_nondegenerate, rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
        DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
        realWith_powDefined, realWith_lt] at hx
    by_contra hn
    rw [not_or, not_lt] at hn
    have ha : env "a" < 0 := lt_of_le_of_ne hn.2 (left_ne_zero_of_mul hx.2.2.ne_zero)
    let f : String → ℝ → ℝ := fun s _ => if s = "k" then 0 else if s = "v" then -1 else 1
    have hk : CondF (Interp.real.withExt (realFns f)) (PowerExt.realWith (realFns f)) env (.int
        (.fn "k" (.args [.var "p"]))) := ((Laws.realWith _).cond _ _).2 (by
        simp only [rule79_nondegenerate, rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
          DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
          realFns_fnDefined]; exact ⟨0, by simp [f]⟩)
    refine (Laws.realWith (realFns f)).not_at_of_integral (fun v => ?_) (fun v => ?_)
      (h (realFns f) hk)
    · simp only [rule79_nondegenerate, rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
        DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
        realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined]
      exact .inl (by simp only [f, String.reduceEq, ite_false, ite_true]; linarith)
    · simp only [rule79_nondegenerate, rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
        DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
        realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined]
      exact fun hd => hn.1 (hd.of_neg (by
          simp only [f, String.reduceEq, ite_false, ite_true]; norm_num))
  · intro h E hk t hF
    refine rule79_nondegenerate_reduction E env (fun c hc => ?_) t hF
    simp only [rule79_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hk
    · refine ((Laws.realWith E).cond _ _).2 ?_
      simpa only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
          DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt] using h

def rule81_nondegenerate : CRule := { rule81 with
  id := rule81.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.int (.var "p")) (.or (.nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .mul (.var "m") (.var "p")) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "p")) (.or (.nint (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "p")) (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.or (.nint (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.var "m") (.var "p"))))),
    .or (.int (.var "p")) (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.or (.nint (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.var "n") (.var "p")))))] }

noncomputable def rule81_nondegenerate.heads : List OSR.HeadSem := rule81.heads

theorem rule81_nondegenerate_reduction (E : Ext ℝ) :
    AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x"
        rule81_nondegenerate.conditions
      rule81_nondegenerate.body rule81_nondegenerate.result rule81_nondegenerate.integrals := by
  refine (Laws.realWith E).reduction_const (by decide) (fun env hc x hF => ?_)
    fun env hc x y hx hy => ?_
  · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt] at hc hF ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂, h₃, h₄⟩ := hc
    obtain ⟨hu, ⟨⟨hv, d₁⟩, hw, d₂⟩, h⟩ := hF
    simp only [hk, hu, hv, hw, hk', true_and]
    obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, e, e'⟩ := RealPow.prod_rule k d₁ d₂ h h₁ h₂ h₃ h₄
    exact ⟨⟨e₁, e₂⟩, ⟨⟨⟨d₁, d₂⟩, h.sub_int k⟩, ⟨e₃, e₄⟩, mul_ne_zero e₃.pow_ne e₄.pow_ne⟩,
      by rw [e, one_mul, mul_assoc, e']⟩
  · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow, realWith_powDefined,
          realWith_lt] at hc hx hy ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂, h₃, h₄⟩ := hc
    obtain ⟨-, ⟨⟨-, d₁⟩, -, d₂⟩, h⟩ := hx
    obtain ⟨-, ⟨⟨-, d₃⟩, -, d₄⟩, h'⟩ := hy
    simp only [hk']
    rw [(RealPow.prod_rule k d₁ d₂ h h₁ h₂ h₃ h₄).2.2.1,
      (RealPow.prod_rule k d₃ d₄ h' h₁ h₂ h₃ h₄).2.2.1]

theorem rule81_nondegenerate_v2fractional_real : CRule.HoldsFX rule81_nondegenerate.heads
    rule81_nondegenerate .real :=
  ⟨by
      simp [Supported, rule81_nondegenerate.heads, rule81.heads],
        fun E _ => rule81_nondegenerate_reduction E⟩

/-- The range of `rule81_nondegenerate` over ℝ: the formula holds for all functions exactly for
    these parameters. -/
theorem rule81_nondegenerate_range (env : String → ℝ) :
    (∀ E : Ext ℝ, CondF (Interp.real.withExt E) (PowerExt.realWith E) env (.int (.fn "k" (.args
        [.var "p"]))) →
      AntiderivRecAt (Interp.real.withExt E) (PowerExt.realWith E) env rule81_nondegenerate.body
          rule81_nondegenerate.result rule81_nondegenerate.integrals) ↔
        ((∃ i : ℤ, env "p" = i) ∨ (¬ ∃ i : ℤ, env "m" * 2⁻¹ = i) ∨
          ∃ i : ℤ, env "m" * env "p" * 2⁻¹ = i) ∧
        ((∃ i : ℤ, env "p" = i) ∨ (¬ ∃ i : ℤ, env "n" * 2⁻¹ = i) ∨
          ∃ i : ℤ, env "n" * env "p" * 2⁻¹ = i) ∧
        ((∃ i : ℤ, env "p" = i) ∨ (¬ ∃ i : ℤ, (env "m" + 1) * 2⁻¹ = i) ∨
          (¬ ∃ i : ℤ, (env "n" + 1) * 2⁻¹ = i) ∨ ∃ i : ℤ, env "m" * env "p" = i) ∧
        ((∃ i : ℤ, env "p" = i) ∨ (¬ ∃ i : ℤ, (env "m" + 1) * 2⁻¹ = i) ∨
          (¬ ∃ i : ℤ, (env "n" + 1) * 2⁻¹ = i) ∨ ∃ i : ℤ, env "n" * env "p" = i) := by
  constructor
  · intro h
    by_cases hp : ∃ i : ℤ, env "p" = i
    · exact ⟨.inl hp, .inl hp, .inl hp, .inl hp⟩
    have int_two : ∀ {t : ℝ} {i : ℤ}, t * 2⁻¹ = i → t = ((i + i : ℤ) : ℝ) := fun h => by
      push_cast
      linear_combination 2 * h
    have int_odd : ∀ {t : ℝ} {i : ℤ}, (t + 1) * 2⁻¹ = i → t = ((2 * (i - 1) + 1 : ℤ) : ℝ) :=
      fun h => by
        push_cast
        linear_combination 2 * h
    have hm : (∃ i : ℤ, env "m" * 2⁻¹ = i) → ∃ i : ℤ, env "m" * env "p" * 2⁻¹ = i := by
      rintro ⟨i, hi⟩
      have hi := int_two hi
      have hie : Even (i + i) := ⟨i, rfl⟩
      have e1 : (-1 : ℝ) ^ env "m" = 1 := RealPow.neg_one_even hi hie
      have key : ∃ l : ℤ, env "m" * env "p" = l := by
        by_contra hl
        let f : String → ℝ → ℝ := fun s _ =>
          if s = "k" then 0 else if s = "v" then -1 else if s = "w" then 1 else 1
        have ev : ∀ y, f "v" y = -1 := fun y => rfl
        have ew : ∀ y, f "w" y = 1 := fun y => rfl
        have hk : CondF (Interp.real.withExt (realFns f)) (PowerExt.realWith (realFns f)) env (.int
            (.fn "k" (.args [.var "p"]))) := ((Laws.realWith _).cond _ _).2 (by
            simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles,
              evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
              not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
              true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
              false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
              Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
              one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
              realFns_fnDefined]; exact ⟨0, by simp [f]⟩)
        refine (Laws.realWith (realFns f)).not_at_of_integral (fun v => ?_) (fun v => ?_)
          (h (realFns f) hk)
        · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles,
            evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
            realFns_fnDefined, ev, ew]
          rw [e1, Real.one_rpow, mul_one]
          exact ⟨⟨.inr ⟨by norm_num, _, hi⟩, .inl one_pos⟩, .inl one_pos⟩
        · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles,
            evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
            realFns_fnDefined, ev, ew]
          exact fun hd => hl (hd.1.of_neg (by norm_num))
      obtain ⟨l, hl⟩ := key
      rcases Int.even_or_odd l with ⟨r, hr⟩ | hlo
      · exact ⟨r, by rw [hl, hr]; push_cast; ring⟩
      exfalso
      let f : String → ℝ → ℝ := fun s y => if s = "k" then 0 else if s = "v" then
        if y = 0 then 1 else -1 else 1
      have ek : ∀ y, f "k" y = 0 := fun y => rfl
      have eo : ∀ y, f "w" y = 1 := fun y => rfl
      have e₀ : f "v" 0 = 1 := by simp [f]
      have e₁ : ∀ v, v ≠ 0 → f "v" v = -1 := fun v hv => by simp [f, hv]
      have z : env "p" + -1 * 0 = env "p" := by ring
      have hk : CondF (Interp.real.withExt (realFns f)) (PowerExt.realWith (realFns f)) env (.int
          (.fn "k" (.args [.var "p"]))) := ((Laws.realWith _).cond _ _).2 (by
          simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles,
            evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
            realFns_fnDefined]; exact ⟨0, by simp [f]⟩)
      refine (Laws.realWith (realFns f)).not_at_of_jump (c₀ := 1) (c₁ := -1) (by decide)
        (fun v => ?_) (by norm_num) ?_ (fun v hv => ?_) (h (realFns f) hk)
      · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
          DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
          realFns_fnDefined, eo]
        rcases eq_or_ne v 0 with rfl | hv
        · rw [e₀, Real.one_rpow, Real.one_rpow, mul_one]
          exact ⟨⟨.inl one_pos, .inl one_pos⟩, .inl one_pos⟩
        · rw [e₁ v hv, e1, Real.one_rpow, mul_one]
          exact ⟨⟨.inr ⟨by norm_num, _, hi⟩, .inl one_pos⟩, .inl one_pos⟩
      · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
          DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
          realFns_fnDefined, ek, e₀, eo, z, Real.one_rpow, mul_one, inv_one]
      · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
          DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
          realFns_fnDefined, ek, e₁ v hv, eo, z, e1, Real.one_rpow, mul_one, one_mul,
          RealPow.neg_one_odd hl hlo, inv_neg, inv_one]
    have hn : (∃ i : ℤ, env "n" * 2⁻¹ = i) → ∃ i : ℤ, env "n" * env "p" * 2⁻¹ = i := by
      rintro ⟨i, hi⟩
      have hi := int_two hi
      have hie : Even (i + i) := ⟨i, rfl⟩
      have e1 : (-1 : ℝ) ^ env "n" = 1 := RealPow.neg_one_even hi hie
      have key : ∃ l : ℤ, env "n" * env "p" = l := by
        by_contra hl
        let f : String → ℝ → ℝ := fun s _ =>
          if s = "k" then 0 else if s = "v" then 1 else if s = "w" then -1 else 1
        have ev : ∀ y, f "v" y = 1 := fun y => rfl
        have ew : ∀ y, f "w" y = -1 := fun y => rfl
        have hk : CondF (Interp.real.withExt (realFns f)) (PowerExt.realWith (realFns f)) env (.int
            (.fn "k" (.args [.var "p"]))) := ((Laws.realWith _).cond _ _).2 (by
            simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles,
              evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
              not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
              true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
              false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
              Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
              one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
              realFns_fnDefined]; exact ⟨0, by simp [f]⟩)
        refine (Laws.realWith (realFns f)).not_at_of_integral (fun v => ?_) (fun v => ?_)
          (h (realFns f) hk)
        · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles,
            evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
            realFns_fnDefined, ev, ew]
          rw [e1, Real.one_rpow, mul_one]
          exact ⟨⟨.inl one_pos, .inr ⟨by norm_num, _, hi⟩⟩, .inl one_pos⟩
        · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles,
            evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
            realFns_fnDefined, ev, ew]
          exact fun hd => hl (hd.2.of_neg (by norm_num))
      obtain ⟨l, hl⟩ := key
      rcases Int.even_or_odd l with ⟨r, hr⟩ | hlo
      · exact ⟨r, by rw [hl, hr]; push_cast; ring⟩
      exfalso
      let f : String → ℝ → ℝ := fun s y => if s = "k" then 0 else if s = "w" then
        if y = 0 then 1 else -1 else 1
      have ek : ∀ y, f "k" y = 0 := fun y => rfl
      have eo : ∀ y, f "v" y = 1 := fun y => rfl
      have e₀ : f "w" 0 = 1 := by simp [f]
      have e₁ : ∀ v, v ≠ 0 → f "w" v = -1 := fun v hv => by simp [f, hv]
      have z : env "p" + -1 * 0 = env "p" := by ring
      have hk : CondF (Interp.real.withExt (realFns f)) (PowerExt.realWith (realFns f)) env (.int
          (.fn "k" (.args [.var "p"]))) := ((Laws.realWith _).cond _ _).2 (by
          simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles,
            evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
            realFns_fnDefined]; exact ⟨0, by simp [f]⟩)
      refine (Laws.realWith (realFns f)).not_at_of_jump (c₀ := 1) (c₁ := -1) (by decide)
        (fun v => ?_) (by norm_num) ?_ (fun v hv => ?_) (h (realFns f) hk)
      · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
          DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
          realFns_fnDefined, eo]
        rcases eq_or_ne v 0 with rfl | hv
        · rw [e₀, Real.one_rpow, Real.one_rpow, mul_one]
          exact ⟨⟨.inl one_pos, .inl one_pos⟩, .inl one_pos⟩
        · rw [e₁ v hv, e1, Real.one_rpow, mul_one]
          exact ⟨⟨.inl one_pos, .inr ⟨by norm_num, _, hi⟩⟩, .inl one_pos⟩
      · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
          DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
          realFns_fnDefined, ek, e₀, eo, z, Real.one_rpow, mul_one, inv_one]
      · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
          DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
          realFns_fnDefined, ek, e₁ v hv, eo, z, e1, Real.one_rpow, mul_one, one_mul,
          RealPow.neg_one_odd hl hlo, inv_neg, inv_one]
    have odd : (∃ i : ℤ, (env "m" + 1) * 2⁻¹ = i) → (∃ i : ℤ, (env "n" + 1) * 2⁻¹ = i) →
        (∃ i : ℤ, env "m" * env "p" = i) ∧ ∃ i : ℤ, env "n" * env "p" = i := by
      rintro ⟨i, hi⟩ ⟨l, hl⟩
      have hi := int_odd hi
      have hl := int_odd hl
      have e1 : (-1 : ℝ) ^ env "m" = -1 := RealPow.neg_one_odd hi ⟨_, rfl⟩
      have e2 : (-1 : ℝ) ^ env "n" = -1 := RealPow.neg_one_odd hl ⟨_, rfl⟩
      by_contra hno
      let f : String → ℝ → ℝ := fun s _ =>
        if s = "k" then 0 else if s = "v" then -1 else if s = "w" then -1 else 1
      have ev : ∀ y, f "v" y = -1 := fun y => rfl
      have ew : ∀ y, f "w" y = -1 := fun y => rfl
      have hk : CondF (Interp.real.withExt (realFns f)) (PowerExt.realWith (realFns f)) env (.int
          (.fn "k" (.args [.var "p"]))) := ((Laws.realWith _).cond _ _).2 (by
          simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles,
            evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
            realFns_fnDefined]; exact ⟨0, by simp [f]⟩)
      refine (Laws.realWith (realFns f)).not_at_of_integral (fun v => ?_) (fun v => ?_)
        (h (realFns f) hk)
      · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
          DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
          realFns_fnDefined, ev, ew]
        rw [e1, e2]
        exact ⟨⟨.inr ⟨by norm_num, _, hi⟩, .inr ⟨by norm_num, _, hl⟩⟩, .inl (by norm_num)⟩
      · simp only [rule81_nondegenerate, rule81, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
          DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt, realFns_fn,
          realFns_fnDefined, ev, ew]
        exact fun hd => hno ⟨hd.1.of_neg (by norm_num), hd.2.of_neg (by norm_num)⟩
    refine ⟨.inr (not_or_of_imp hm), .inr (not_or_of_imp hn), .inr ?_, .inr ?_⟩
    · rw [← or_assoc, ← not_and_or]
      exact not_or_of_imp fun h => (odd h.1 h.2).1
    · rw [← or_assoc, ← not_and_or]
      exact not_or_of_imp fun h => (odd h.1 h.2).2
  · intro h E hk t hF
    refine rule81_nondegenerate_reduction E env (fun c hc => ?_) t hF
    simp only [rule81_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact hk
    · refine ((Laws.realWith E).cond _ _).2 ?_
      simpa only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
          DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt] using h.1
    · refine ((Laws.realWith E).cond _ _).2 ?_
      simpa only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
          DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt] using h.2.1
    · refine ((Laws.realWith E).cond _ _).2 ?_
      simpa only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
          DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt] using h.2.2.1
    · refine ((Laws.realWith E).cond _ _).2 ?_
      simpa only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
          DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt] using h.2.2.2

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule61_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule61.conditions rule61.body rule61.result rule61.integrals := by
  refine L.reduction (derivative% rule61) rfl (by decide) fun env hc x hF => ?_
  simp only [rule61, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hb₀ : a + b * I.cos (d + e * x) ^ 2 + c * I.sin (d + e * x) ^ 2 =
      a + c := by
    linear_combination I.cos (d + e * x) ^ 2 * hc.1 + c * L.fn.sq (d + e * x)
  simp only [hb₀] at hF ⊢
  refine ⟨by tauto, ?_⟩
  first
    | trivial
    | ring1
    | exact ⟨by tauto, by ring1⟩

theorem rule61_v2fractional_real : CRule.HoldsFX rule61.heads rule61 .real :=
  ⟨by simp [Supported, rule61.heads], fun E _ => rule61_reduction (Laws.realWith E)⟩

theorem rule61_v2fractional_complex : CRule.HoldsFX rule61.heads rule61 .complex :=
  ⟨by simp [Supported, rule61.heads], fun E _ => rule61_reduction (Laws.complexWith E)⟩

theorem rule62_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule62.conditions rule62.body rule62.result rule62.integrals := by
  refine L.reduction (derivative% rule62) rfl (by decide) fun env hc x hF => ?_
  simp only [rule62, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hs : I.cos (d + e * x) ≠ 0 := L.fn.tan_ne _ (by tauto)
  have hb₀ : a + b * I.tan (d + e * x) ^ 2 + c * I.fn .sec (d + e * x) ^ 2 =
      a + c := by
    linear_combination I.tan (d + e * x) ^ 2 * hc.1 - c * L.fn.tan_sq_sec hs
  simp only [hb₀] at hF ⊢
  refine ⟨by tauto, ?_⟩
  first
    | trivial
    | ring1
    | exact ⟨by tauto, by ring1⟩

theorem rule62_v2fractional_real : CRule.HoldsFX rule62.heads rule62 .real :=
  ⟨by simp [Supported, rule62.heads], fun E _ => rule62_reduction (Laws.realWith E)⟩

theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex :=
  ⟨by simp [Supported, rule62.heads], fun E _ => rule62_reduction (Laws.complexWith E)⟩

theorem rule63_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  refine L.reduction (derivative% rule63) rfl (by decide) fun env hc x hF => ?_
  simp only [rule63, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hs : I.sin (d + e * x) ≠ 0 := L.fn.cot_ne _ (by tauto)
  have hb₀ : a + b * I.fn .cot (d + e * x) ^ 2 + c * I.fn .csc (d + e * x) ^ 2 =
      a + c := by
    linear_combination I.fn .cot (d + e * x) ^ 2 * hc.1 - c * L.fn.cot_sq_csc hs
  simp only [hb₀] at hF ⊢
  refine ⟨by tauto, ?_⟩
  first
    | trivial
    | ring1
    | exact ⟨by tauto, by ring1⟩

theorem rule63_v2fractional_real : CRule.HoldsFX rule63.heads rule63 .real :=
  ⟨by simp [Supported, rule63.heads], fun E _ => rule63_reduction (Laws.realWith E)⟩

theorem rule63_v2fractional_complex : CRule.HoldsFX rule63.heads rule63 .complex :=
  ⟨by simp [Supported, rule63.heads], fun E _ => rule63_reduction (Laws.complexWith E)⟩

theorem rule72_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule72.conditions rule72.body rule72.result rule72.integrals := by
  refine L.reduction (derivative% rule72) rfl (by decide) fun env hc x hF => ?_
  simp only [rule72, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨⟨n, rfl⟩, ⟨k, rfl⟩, -⟩ := hc
  have hs : I.cos (c + d * x) ≠ 0 := L.fn.tan_ne _ (by tauto)
  have ht : P.powDefined (I.tan (c + d * x)) n := by tauto
  have hv : I.sin (c + d * x) ≠ 0 := fun h => L.pow.ne_zero _ _ ht (by
      rw [L.fn.tan_eq, h, zero_mul])
  have hp : P.powDefined (a * P.pow (I.tan (c + d * x)) n + b * P.pow (I.fn .sec
      (c + d * x)) n) k := by
    tauto
  have hb₀ : a * P.pow (I.tan (c + d * x)) n + b * P.pow (I.fn .sec (c + d * x)) n =
      I.fn .sec (c + d * x) ^ n * (b + a * I.sin (c + d * x) ^ n) := by
    rw [L.pow.pow_int, L.pow.pow_int, L.fn.tan_eq, L.fn.sec_eq, mul_zpow]
    ring
  rw [hb₀] at hp ⊢
  have h₀ := L.pow.ne_zero _ _ hp
  have hse : I.fn .sec (c + d * x) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero hs
  have e₁ := L.pow.int_defined _ (n * k) hse
  have e₂ := L.pow.int_defined _ n hv
  have e₃ := L.pow.int_defined _ k (right_ne_zero_of_mul h₀)
  have e₄ := L.pow.pow_int (I.fn .sec (c + d * x)) (n * k)
  rw [Int.cast_mul] at e₁ e₄
  rw [← L.pow.pow_int (I.sin (c + d * x)) n] at e₃ ⊢
  refine ⟨by tauto, ?_⟩
  rw [e₄, L.pow.pow_int _ k, L.pow.pow_int _ k, mul_zpow, zpow_mul]
  ring

theorem rule72_v2fractional_real : CRule.HoldsFX rule72.heads rule72 .real :=
  ⟨by simp [Supported, rule72.heads], fun E _ => rule72_reduction (Laws.realWith E)⟩

theorem rule72_v2fractional_complex : CRule.HoldsFX rule72.heads rule72 .complex :=
  ⟨by simp [Supported, rule72.heads], fun E _ => rule72_reduction (Laws.complexWith E)⟩

theorem rule73_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule73.conditions rule73.body rule73.result rule73.integrals := by
  refine L.reduction (derivative% rule73) rfl (by decide) fun env hc x hF => ?_
  simp only [rule73, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨⟨n, rfl⟩, ⟨k, rfl⟩, -⟩ := hc
  have hs : I.sin (c + d * x) ≠ 0 := L.fn.cot_ne _ (by tauto)
  have ht : P.powDefined (I.fn .cot (c + d * x)) n := by tauto
  have hv : I.cos (c + d * x) ≠ 0 := fun h => L.pow.ne_zero _ _ ht (by
      rw [L.fn.cot_eq, h, zero_mul])
  have hp : P.powDefined (a * P.pow (I.fn .cot (c + d * x)) n + b * P.pow (I.fn .csc
      (c + d * x)) n) k := by
    tauto
  have hb₀ : a * P.pow (I.fn .cot (c + d * x)) n + b * P.pow (I.fn .csc (c + d * x)) n =
      I.fn .csc (c + d * x) ^ n * (b + a * I.cos (c + d * x) ^ n) := by
    rw [L.pow.pow_int, L.pow.pow_int, L.fn.cot_eq, L.fn.csc_eq, mul_zpow]
    ring
  rw [hb₀] at hp ⊢
  have h₀ := L.pow.ne_zero _ _ hp
  have hse : I.fn .csc (c + d * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero hs
  have e₁ := L.pow.int_defined _ (n * k) hse
  have e₂ := L.pow.int_defined _ n hv
  have e₃ := L.pow.int_defined _ k (right_ne_zero_of_mul h₀)
  have e₄ := L.pow.pow_int (I.fn .csc (c + d * x)) (n * k)
  rw [Int.cast_mul] at e₁ e₄
  rw [← L.pow.pow_int (I.cos (c + d * x)) n] at e₃ ⊢
  refine ⟨by tauto, ?_⟩
  rw [e₄, L.pow.pow_int _ k, L.pow.pow_int _ k, mul_zpow, zpow_mul]
  ring

theorem rule73_v2fractional_real : CRule.HoldsFX rule73.heads rule73 .real :=
  ⟨by simp [Supported, rule73.heads], fun E _ => rule73_reduction (Laws.realWith E)⟩

theorem rule73_v2fractional_complex : CRule.HoldsFX rule73.heads rule73 .complex :=
  ⟨by simp [Supported, rule73.heads], fun E _ => rule73_reduction (Laws.complexWith E)⟩

end

end OSR.Rubi.S4_7_5
