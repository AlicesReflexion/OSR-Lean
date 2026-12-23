module

public import OSR.Toolkit.RootLeaves

@[expose] public section

/-!
# Powers of `x` in terms of a root of `c x`, over ℝ
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

/-- `b x ^ n = b y ^ (k n) / c ^ n`, where `y = (c x) ^ (1/k)` and `m` is not an integer. -/
theorem Agree.scaled_pow {E : Ext ℝ} {env : String → ℝ} {q : ℚ} {v y w : ℝ} {b : String}
    (r : RootAt (Interp.real.withExt E) (PowerExt.realWith E) env "x" (.app2 .mul (.var "c") (.var "x"))
      "m" q v y w) (hm : ¬ ∃ k : ℤ, env "m" = k) (hbx : b ≠ "x") :
    Agree (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v)
      (Function.update env "x" y) (.app2 .mul (.var b) (.pow (.var "x") (.var "n")))
      (.app2 .mul (.app2 .mul (.var b) (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩
        (.args [.var "m"])) (.var "n")))) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) := by
  intro h
  have hn : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "n" = k := by
    have := h.2.2.2.resolve_left (by simp [Expr.closed])
    simp only [evalF, Function.update_self, Function.update_of_ne (show "n" ≠ "x" by decide)] at this
    exact this
  have hk : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hu : 0 < env "c" * v := by
    have := r.root_defined
    simp only [evalF, Function.update_self, Function.update_of_ne (show "c" ≠ "x" by decide)] at this
    refine this.resolve_right fun ⟨_, k, hk'⟩ => hm ?_
    have h₁ : (k : ℝ) * q.den = 1 := by rw [← hk', inv_mul_cancel₀ hk]
    have h₂ : k * q.den = 1 := by exact_mod_cast h₁
    have h₃ : (q.den : ℤ) ∣ 1 := ⟨k, by rw [mul_comm, h₂]⟩
    have h₄ : q.den = 1 := by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h₃
    refine ⟨q.num, r.exp.trans ?_⟩
    rw [Rat.cast_def, h₄]
    simp
  have hy : y = (env "c" * v) ^ (q.den : ℝ)⁻¹ := by
    have := r.root
    simp only [evalF, Function.update_self, Function.update_of_ne (show "c" ≠ "x" by decide)] at this
    exact this
  have hy₀ : 0 < y := by
    rw [hy]
    exact Real.rpow_pos_of_pos hu _
  have hp : y ^ ((q.den : ℝ) * env "n") = env "c" ^ env "n" * v ^ env "n" := by
    rw [hy, ← Real.rpow_mul hu.le, inv_mul_cancel_left₀ hk]
    rcases hn with hv | ⟨hv, k, hk⟩
    · exact Real.mul_rpow (pos_of_mul_pos_left hu hv.le).le hv.le
    · rw [hk, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
  have hc : env "c" ≠ 0 := left_ne_zero_of_mul hu.ne'
  have hcn : 0 < env "c" ∨ env "c" ≠ 0 ∧ ∃ k : ℤ, env "n" = k :=
    hn.imp (fun hv => pos_of_mul_pos_left hu hv.le) fun h => ⟨hc, h.2⟩
  have hcp : env "c" ^ env "n" ≠ 0 := by
    rcases hcn with h | ⟨h, k, hk⟩
    · exact (Real.rpow_pos_of_pos h _).ne'
    · rw [hk, Real.rpow_intCast]
      exact zpow_ne_zero _ h
  obtain ⟨d, e⟩ := r.times (n := "n")
  have eN : ∀ s, s ≠ "x" → evalF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" y)
      (.var s) = env s := fun s hs => Function.update_of_ne hs _ _
  have e₁ : evalF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" y)
      (.pow (.var "c") (.var "n")) = env "c" ^ env "n" := by
    change (evalF _ _ _ (.var "c") : ℝ) ^ (evalF _ _ _ (.var "n") : ℝ) = _
    rw [eN _ (by decide), eN _ (by decide)]
  refine ⟨⟨⟨trivial, trivial, d, .inr (.inl ?_)⟩, defined_inv _ ⟨trivial, trivial, .inr ?_⟩ ?_⟩, ?_⟩
  · rw [eval_var, Function.update_self]
    exact hy₀
  · rw [eN _ (by decide), eN _ (by decide)]
    exact hcn
  · rwa [e₁]
  · rw [eval_mul, eval_mul, eval_inv (PowerCalc.realWith E), e₁, eN _ hbx, eval_mul, eval_var,
      Function.update_of_ne hbx, show evalF (Interp.real.withExt E) (PowerExt.realWith E)
      (Function.update env "x" y) (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩
        (.args [.var "m"])) (.var "n"))) = (y ^ ((q.den : ℝ) * env "n") : ℝ) from by
        change (evalF _ _ _ (.var "x") : ℝ) ^ (evalF _ _ _ (.app2 .mul _ _) : ℝ) = _
        rw [e, eval_var, Function.update_self], hp,
      show evalF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v)
        (.pow (.var "x") (.var "n")) = (v ^ env "n" : ℝ) from by
        change (evalF _ _ _ (.var "x") : ℝ) ^ (evalF _ _ _ (.var "n") : ℝ) = _
        rw [eval_var, eval_var, Function.update_self, Function.update_of_ne (by decide)]]
    field_simp

end OSR.FractionalPower
