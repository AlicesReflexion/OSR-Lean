module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_5.Stated3
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealPowers
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.TrigUnknown

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_5

/-! An unknown function of a trigonometric or hyperbolic function. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule83_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule83.x rule83.conditions rule83.body rule83.result
      rule83.integrals rule83.substs :=
  antiderivSubstHoldsF_unknown_alone K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.half (e := "e") K ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int 2) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_alone K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by
          push_cast
          field_simp)
      ⟩

theorem rule83_v2fractional_real : CRule.HoldsFX rule83.heads rule83 .real :=
  ⟨by simp [Supported, rule83.heads], fun E _ =>
    rule83_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule83_v2fractional_complex : CRule.HoldsFX rule83.heads rule83 .complex :=
  ⟨by simp [Supported, rule83.heads], fun E _ =>
    rule83_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem listRule72_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P listRule72.x listRule72.conditions listRule72.body listRule72.result
      listRule72.integrals listRule72.substs :=
  antiderivSubstHoldsF_unknown_alone K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.half (e := "e") K ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int 2) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_alone K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by
          push_cast
          field_simp)
      ⟩

theorem listRule72_v2fractional_real : CRule.HoldsFX listRule72.heads listRule72 .real :=
  ⟨by simp [Supported, listRule72.heads], fun E _ =>
    listRule72_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem listRule72_v2fractional_complex : CRule.HoldsFX listRule72.heads listRule72 .complex :=
  ⟨by simp [Supported, listRule72.heads], fun E _ =>
    listRule72_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule69_reduction (E : Ext ℝ) :
    AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule69.conditions
      rule69.body rule69.result rule69.integrals := by
  refine (Laws.realWith E).reduction_const (by decide) (fun env hc x hF => ?_)
    fun env hc x y hx hy => ?_
  · simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt] at hc hF ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂⟩ := hc
    obtain ⟨hu, ⟨hv, h⟩, hV⟩ := hF
    simp only [hk, hu, hv, hk', true_and]
    obtain ⟨ha, d, d', -, e⟩ := h.nested_rule k hV h₁ h₂
    exact ⟨d, ⟨⟨.int_pow ha k, h, hV.sub_int k⟩, d', d'.pow_ne⟩, by rw [mul_left_comm, e]⟩
  · simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow, realWith_powDefined,
          realWith_lt] at hc hx hy ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂⟩ := hc
    simp only [hk']
    rw [(hx.2.1.2.nested_rule k hx.2.2 h₁ h₂).2.2.2.1,
      (hy.2.1.2.nested_rule k hy.2.2 h₁ h₂).2.2.2.1]

theorem rule69_v2fractional_real : CRule.HoldsFX rule69.heads rule69 .real :=
  ⟨by simp [Supported, rule69.heads], fun E _ => rule69_reduction E⟩

/-- The range of `rule69` over ℝ: the formula holds for all functions exactly for these parameters,
    if `d ≠ 0`,
provided the integrand has a value for some functions. -/
theorem rule69_range (env : String → ℝ) (hd : env "d" ≠ 0)
    (hv : ∃ (E : Ext ℝ) (x : ℝ), DefinedF (Interp.real.withExt E) (PowerExt.realWith E)
      (Function.update env "x" x) rule69.body) :
    (∀ E : Ext ℝ, CondF (Interp.real.withExt E) (PowerExt.realWith E) env (.int (.fn "k" (.args
        [.var "n"]))) →
      AntiderivRecAt (Interp.real.withExt E) (PowerExt.realWith E) env rule69.body rule69.result
          rule69.integrals) ↔
        ((∃ i : ℤ, env "n" = i) ∨ (∃ i : ℤ, env "n" * env "p" * 2⁻¹ = i) ∨ (¬ ∃ i : ℤ,
            env "p" = i) ∨
          ∃ i : ℤ, (env "p" + 1) * 2⁻¹ = i) ∧
        ((∃ i : ℤ, env "n" = i) ∨ (∃ i : ℤ, env "n" * env "p" = i) ∨ (¬ ∃ i : ℤ, env "p" = i) ∨
          0 < env "a") := by
  constructor
  · intro h
    obtain ⟨E, x, hx⟩ := hv
    have hx := ((Laws.realWith E).read _ _).2.1 hx
    simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
        evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
        realWith_powDefined, realWith_lt] at hx
    have hb : env "b" ≠ 0 := left_ne_zero_of_mul hx.2.1.2.ne_zero
    have ha : env "a" ≠ 0 := left_ne_zero_of_mul hx.2.2.ne_zero
    by_cases hn : ∃ i : ℤ, env "n" = i
    · exact ⟨.inl hn, .inl hn⟩
    by_cases hp : ∃ i : ℤ, env "p" = i
    swap
    · exact ⟨.inr (.inr (.inl hp)), .inr (.inr (.inl hp))⟩
    obtain ⟨j, hj⟩ := hp
    have key : 0 < env "a" * (-1) ^ env "p" → ∃ i : ℤ, env "n" * env "p" = i := by
      intro h0
      by_contra hnp
      let f : String → ℝ → ℝ := fun s _ =>
        if s = "k" then 0 else if s = "F" then -(env "b")⁻¹ else 1
      have e : ∀ y, env "b" * f "F" y = -1 := fun y => by
        simp only [f, String.reduceEq, ite_false, ite_true]
        rw [mul_neg, mul_inv_cancel₀ hb]
      have hk : CondF (Interp.real.withExt (realFns f)) (PowerExt.realWith (realFns f)) env (.int
          (.fn "k" (.args [.var "n"]))) := ((Laws.realWith _).cond _ _).2 (by
          simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
            evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
            Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
            Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
            Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
            realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined]; exact ⟨0, by
            simp [f]⟩)
      refine (Laws.realWith (realFns f)).not_at_of_integral (fun v => ?_) (fun v => ?_)
        (h (realFns f) hk)
      · simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
          evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined, e]
        exact ⟨.inr ⟨by norm_num, j, hj⟩, .inl h0⟩
      · simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
          evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined, e]
        exact fun hd => hnp (hd.of_neg (by norm_num))
    rcases Int.even_or_odd j with hje | hjo
    · have ha0 : 0 < env "a" := by
        have h1 := hx.2.2.pos hn
        have h2 : 0 < (env "b" * (Interp.real.withExt E).ext.fn "F" [env "c" + env "d" * x]) ^
            env "p" := by
          rw [hj, Real.rpow_intCast]
          exact hje.zpow_pos hx.2.1.2.ne_zero
        exact pos_of_mul_pos_left h1 h2.le
      refine ⟨?_, .inr (.inr (.inr ha0))⟩
      obtain ⟨l, hl⟩ := key (by rw [RealPow.neg_one_even hj hje, mul_one]; exact ha0)
      rcases Int.even_or_odd l with ⟨r, hr⟩ | hlo
      · exact .inr (.inl ⟨r, by rw [hl, hr]; push_cast; ring⟩)
      exfalso
      let f : String → ℝ → ℝ := fun s y => if s = "k" then 0 else if s = "F" then
        if y = env "c" then (env "b")⁻¹ else -(env "b")⁻¹ else 1
      have ek : ∀ y, f "k" y = 0 := fun y => rfl
      have e₀ : env "b" * f "F" (env "c" + env "d" * 0) = 1 := by
        simp only [f, String.reduceEq, ite_false, ite_true, mul_zero, add_zero]
        exact mul_inv_cancel₀ hb
      have e₁ : ∀ v, v ≠ 0 → env "b" * f "F" (env "c" + env "d" * v) = -1 := fun v hv => by
        have : env "c" + env "d" * v ≠ env "c" := by simp [hd, hv]
        simp only [f, String.reduceEq, ite_false, ite_true, this]
        rw [mul_neg, mul_inv_cancel₀ hb]
      have z : env "n" + -1 * 0 = env "n" := by ring
      have hk : CondF (Interp.real.withExt (realFns f)) (PowerExt.realWith (realFns f)) env (.int
          (.fn "k" (.args [.var "n"]))) := ((Laws.realWith _).cond _ _).2 (by
          simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
            evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
            Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
            Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
            Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
            realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined]; exact ⟨0, by
            simp [f]⟩)
      refine (Laws.realWith (realFns f)).not_at_of_jump (c₀ := env "a" ^ env "n")
        (c₁ := -env "a" ^ env "n") (by decide) (fun v => ?_)
        (by have := Real.rpow_pos_of_pos ha0 (env "n"); linarith) ?_ (fun v hv => ?_)
        (h (realFns f) hk)
      · simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
          evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined]
        rcases eq_or_ne v 0 with rfl | hv
        · rw [e₀]
          exact ⟨.inl one_pos, .inl (by rw [Real.one_rpow, mul_one]; exact ha0)⟩
        · rw [e₁ v hv]
          exact ⟨.inr ⟨by norm_num, j, hj⟩,
            .inl (by rw [RealPow.neg_one_even hj hje, mul_one]; exact ha0)⟩
      · simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
          evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined, ek, e₀, z]
        rw [Real.one_rpow, Real.one_rpow, Real.rpow_zero, mul_one, one_mul, inv_one, mul_one]
      · simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
          evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined, ek, e₁ v hv, z]
        rw [RealPow.neg_one_even hj hje, RealPow.neg_one_odd ((mul_comm _ _).trans hl) hlo,
          Real.rpow_zero, mul_one, one_mul, inv_neg, inv_one, mul_neg, mul_one]
    · refine ⟨.inr (.inr (.inr ?_)), ?_⟩
      · obtain ⟨r, hr⟩ := hjo
        exact ⟨r + 1, by rw [hj, hr]; push_cast; ring⟩
      · rcases lt_or_gt_of_ne ha with h0 | h0
        · exact .inr (.inl (key (by rw [RealPow.neg_one_odd hj hjo]; linarith)))
        · exact .inr (.inr (.inr h0))
  · intro h E hk t hF
    refine rule69_reduction E env (fun c hc => ?_) t hF
    simp only [rule69, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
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
          realWith_powDefined, realWith_lt] using h.2

end

end OSR.Rubi.S4_7_5
