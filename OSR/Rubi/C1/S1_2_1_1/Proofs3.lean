module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_1.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.QuadraticRoot
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_1

section
open OSR OSR.Calculus OSR.Rubi.Stated.Common OSR.FractionalPower

/-- The root of a quadratic; the zero of `b + 2 c x` is left out. -/
theorem listRule18_v2fractional_real : CRule.HoldsFX listRule18.heads listRule18 .real := by
  refine ⟨by simp [Supported, listRule18.heads, Heads.denominator], fun E hE => ?_⟩
  have D : ReadsDenominator (Interp.real.withExt E) :=
    hE Heads.denominator (by simp [listRule18.heads]) _ rfl
  have K := PowerCalc.realWith E
  have hs : ∀ (env : String → ℝ) (v : ℝ), evalF (Interp.real.withExt E) (PowerExt.realWith E)
      (Function.update env "x" v) slope = env "b" + 2 * env "c" * v := fun env v => by
    simp [evalF]
  have hds : ∀ A : String → ℝ, DefinedF (Interp.real.withExt E) (PowerExt.realWith E) A slope :=
    fun _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
  have hd : ∀ (env : String → ℝ) (v : ℝ),
      HasStrictDerivAt (fun v => env "b" + 2 * env "c" * v) (2 * env "c") v := fun env v => by
    simpa using ((hasStrictDerivAt_id v).const_mul (2 * env "c")).const_add (env "b")
  have hc₀ : ∀ env : String → ℝ, (∀ c ∈ listRule18.conditions, CondF (Interp.real.withExt E)
      (PowerExt.realWith E) env c) → env "c" ≠ 0 := fun env hc =>
    ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl))
  change ExcludedIsolatedF _ _ "x" listRule18.conditions listRule18.body [slope] ∧
    AntiderivSubstHoldsF _ _ "x" listRule18.conditions (away listRule18.body [slope])
      listRule18.result listRule18.integrals listRule18.substs
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    refine Filter.Eventually.mono ?_ fun v hv => ⟨hds _, (hs env v).trans_ne hv⟩
    by_cases h : env "b" + 2 * env "c" * t = 0
    · refine eventually_nhdsWithin_of_forall fun v hv h₀ => hv ?_
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (hc₀ env hc)) (by linear_combination h₀ - h)
    · exact nhdsWithin_le_nhds ((hd env t).hasDerivAt.continuousAt.eventually_ne h)
  · refine antiderivSubstHoldsF_rootOf_deriv (e := .var "p") (g := quadratic) (x := "x") K
      (Toolkit.PowerAlg.realWith E) D (by decide) fun env hc => ?_
    obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2
    replace hq : env "p" = q := hq
    refine ⟨q, fun v => q.den * (|env "b" + 2 * env "c" * v| * (env "b" + 2 * env "c" * v)⁻¹),
      fun v => ⟨trivial, by rw [← hq]; exact Function.update_of_ne (by decide) _ _⟩,
      fun v u hu hF => ?_⟩
    obtain ⟨hF, h₂⟩ := (definedF_away _ _ _ _ _).1 hF
    have h₀ := (h₂ _ (List.mem_singleton_self _)).2
    rw [hs] at h₀
    have hq' : ∀ w, evalF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" w)
        quadratic = env "a" + env "b" * w + env "c" * w ^ 2 := fun w => by
      rw [quadratic, eval_add, eval_add, eval_mul, eval_mul, eval_sq K]
      simp only [eval_var, Function.update_self, Function.update_of_ne (show "a" ≠ "x" by decide),
        Function.update_of_ne (show "b" ≠ "x" by decide), Function.update_of_ne (show "c" ≠ "x" by decide)]
    have hp : (PowerExt.realWith E).powDefined u q := by
      have := hF.2.2.resolve_left (by simp [Expr.closed])
      change (PowerExt.realWith E).powDefined (evalF _ _ _ quadratic) (Function.update env "x" v "p") at this
      rwa [hu, Function.update_of_ne (by decide), hq] at this
    rw [hq'] at hu
    refine ⟨hasDerivAt_sign (hd env v).hasDerivAt.continuousAt h₀ _, fun B hB hx => ?_, hF.1, hp,
      env "b" + 2 * env "c" * v, ?_, h₀, fun y hy hyu hpq _ _ => ?_⟩
    · obtain ⟨d, e⟩ := D.den_eval (P := PowerExt.realWith E) (A := B) (e := .var "p") trivial
        ((hB "p" (by decide) (by decide)).trans hq)
      have hB' : B = Function.update B "x" v := by rw [← hx, Function.update_eq_self]
      have e₁ : evalF (Interp.real.withExt E) (PowerExt.realWith E) B slope =
          env "b" + 2 * env "c" * v := by
        rw [hB', hs, hB "b" (by decide) (by decide), hB "c" (by decide) (by decide)]
      have e₂ : evalF (Interp.real.withExt E) (PowerExt.realWith E) B (.pow slope (.int 2)) =
          (env "b" + 2 * env "c" * v) ^ 2 := by rw [eval_sq K, e₁]
      refine ⟨⟨⟨d, defined_sq _ (hds B), trivial, ⟨((Interp.real.withExt E).toInt?_eq _ 2).2 rfl, ?_⟩⟩,
        defined_inv _ (hds B) (e₁.trans_ne h₀)⟩, ?_⟩
      · rw [e₂]
        exact sq_nonneg _
      · rw [eval_mul, eval_mul, e, eval_inv K, e₁, mul_assoc]
        congr 2
        change √(evalF _ _ _ (.pow slope (.int 2))) = _
        rw [e₂, Real.sqrt_sq_eq_abs]
    · simp only [hq']
      have := ((((hasStrictDerivAt_id v).const_mul (env "b")).const_add (env "a")).add
        (((hasStrictDerivAt_id v).pow 2).const_mul (env "c")))
      refine (this.congr_deriv ?_)
      simp
      ring
    · have hk : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
      have hB : ∀ n, n ≠ "x" → Function.update env "x" y n = env n := fun n hn =>
        Function.update_of_ne hn _ _
      obtain ⟨d, e⟩ := D.den_eval (P := PowerExt.realWith E) (A := Function.update env "x" y)
        (e := .var "p") trivial ((hB "p" (by decide)).trans hq)
      obtain ⟨d₁, e₁⟩ := K.int_power (b := .var "x") (u := y) (z := q.den) trivial
        ((eval_var _).trans (Function.update_self _ _ _)) hy d (by rw [e]; simp)
      obtain ⟨d₂, e₂⟩ := K.int_power (b := .var "x") (u := y) (z := q.num + q.den - 1)
        (e := .app2 .add (.app2 .mul (den (.var "p")) (.app2 .add (.var "p") (.int 1)))
          (.app2 .mul (.int (-1)) (.int 1))) trivial ((eval_var _).trans (Function.update_self _ _ _)) hy
        ⟨⟨d, trivial, trivial⟩, trivial, trivial⟩ (by
          simp only [eval_mul, eval_add, eval_int, eval_var, e, hB "p" (by decide), hq]
          rw [Rat.cast_def]
          push_cast
          field_simp
          ring)
      have e₃ : evalF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" y)
          (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul
            (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.int 4) (.var "c"))
              (.pow (.var "x") (den (.var "p"))))) = (env "b" + 2 * env "c" * v) ^ 2 := by
        simp only [eval_mul, eval_add, eval_int, eval_var, eval_sq K, e₁, zpow_natCast, hyu, ← hu,
          hB "a" (by decide), hB "b" (by decide), hB "c" (by decide)]
        push_cast
        ring
      have e₄ : evalF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" y)
          (.app2 .root (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
            (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.int 4)
              (.var "c")) (.pow (.var "x") (den (.var "p"))))) (.int 2)) =
          |env "b" + 2 * env "c" * v| := by
        rw [← Real.sqrt_sq_eq_abs, ← e₃]
        rfl
      refine ⟨⟨d₂, defined_inv _ ⟨⟨⟨defined_sq _ trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩,
        ⟨trivial, trivial⟩, d₁⟩, trivial, ((Interp.real.withExt E).toInt?_eq _ 2).2 rfl, ?_⟩
        (e₄.trans_ne (abs_ne_zero.2 h₀))⟩, ?_⟩
      · rw [e₃]
        exact sq_nonneg _
      · rw [evalF_away]
        change (PowerExt.realWith E).pow (evalF _ _ _ quadratic) (Function.update env "x" v "p") = _
        rw [hq', hu, Function.update_of_ne (by decide), hq, hpq]
        change _ = _ * (evalF _ _ _ (.app2 .mul _ (.pow _ (.int (-1)))) * _)
        erw [eval_mul, e₂, eval_inv K, e₄]
        beta_reduce
        have := abs_ne_zero.2 h₀
        rw [← hyu, zpow_sub_one₀ hy, zpow_add₀ hy, zpow_natCast]
        have := pow_ne_zero q.den hy
        generalize |env "b" + 2 * env "c" * v| = Z at *
        generalize env "b" + 2 * env "c" * v = W at *
        generalize y ^ q.den = U at *
        generalize y ^ q.num = V at *
        field_simp

end

end OSR.Rubi.S1_2_1_1
