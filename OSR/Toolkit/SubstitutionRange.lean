module

public import OSR.Toolkit.QuotientWeight

@[expose] public section

/-!
# The exact range of a rule that substitutes `y = x ^ n / (a + b x ^ n)`

`AntiderivSubstAt` is the statement of a substitution rule for one choice of its parameters. Where
the integrand of the result has no value at the substituted point, the statement is false.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜]

/-- A rule with substitutions holds for the parameters `env`. -/
def AntiderivSubstAt (I : Interp 𝕜) (P : PowerExt I) (x : String) (env : String → 𝕜) (F G : Expr)
    (ints subs : List (String × Expr)) : Prop :=
  ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) →
    (∀ i ∈ ints, (∀ᶠ v in 𝓝 t, ∀ g, subs.lookup i.1 = some g →
        DefinedF I P (Function.update env x v) g) ∧
      ∀ᶠ u in 𝓝 (substAtF I P env subs x i.1 t), DefinedF I P (Function.update env x u) i.2) ∧
    ∀ Φ : String → 𝕜 → 𝕜,
      (∀ i ∈ ints, HasDerivAt (Φ i.1)
        (evalF I P (Function.update env x (substAtF I P env subs x i.1 t)) i.2)
        (substAtF I P env subs x i.1 t)) →
        (∀ᶠ v in 𝓝 t, DefinedF I P (substEnvF I P env (ints.map (·.1)) subs Φ x v) G) ∧
          HasDerivAt (fun v => evalF I P (substEnvF I P env (ints.map (·.1)) subs Φ x v) G)
            (evalF I P (Function.update env x t) F) t

theorem antiderivSubstHoldsF_iff {I : Interp 𝕜} {P : PowerExt I} {x : String} {cs : List Cond}
    {F G : Expr} {ints subs : List (String × Expr)} :
    AntiderivSubstHoldsF I P x cs F G ints subs ↔
      ∀ env, (∀ c ∈ cs, CondF I P env c) → AntiderivSubstAt I P x env F G ints subs := Iff.rfl

/-- The integrand of the result needs a value at the substituted point. -/
theorem AntiderivSubstAt.defined {I : Interp 𝕜} {P : PowerExt I} {x N : String} {env : String → 𝕜}
    {F G H g : Expr} {t : 𝕜} (h : AntiderivSubstAt I P x env F G [(N, H)] [(N, g)])
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) :
    DefinedF I P (Function.update env x (evalF I P (Function.update env x t) g)) H := by
  have := ((h t hF).1 (N, H) (List.mem_singleton.2 rfl)).2.self_of_nhds
  simpa [substAtF] using this

namespace RealRule

variable {A : String → ℝ} {a b n p v : ℝ}

theorem cond_int {e : Expr} : CondF Interp.real PowerExt.real A (.int e) ↔
    DefinedF Interp.real PowerExt.real A e ∧ ∃ k : ℤ, evalF Interp.real PowerExt.real A e = k :=
  ⟨fun h => ⟨h.1, int h⟩, fun h => ⟨h.1, h.2.imp fun _ => (Interp.real.toInt?_eq _ _).2⟩⟩

theorem cond_nint {e : Expr} : CondF Interp.real PowerExt.real A (.nint e) ↔
    DefinedF Interp.real PowerExt.real A e ∧ ¬ ∃ k : ℤ, evalF Interp.real PowerExt.real A e = k :=
  ⟨fun h => ⟨h.1, not_int h⟩,
    fun h => ⟨h.1, fun ⟨k, hk⟩ => h.2 ⟨k, (Interp.real.toInt?_eq _ _).1 hk⟩⟩⟩

theorem cond_or {c d : Cond} : CondF Interp.real PowerExt.real A (.or c d) ↔
    CondF Interp.real PowerExt.real A c ∨ CondF Interp.real PowerExt.real A d := Iff.rfl

theorem cond_gt {e f : Expr} : CondF Interp.real PowerExt.real A (.gt e f) ↔
    DefinedF Interp.real PowerExt.real A e ∧ DefinedF Interp.real PowerExt.real A f ∧
      evalF Interp.real PowerExt.real A f < evalF Interp.real PowerExt.real A e := Iff.rfl

/-- `(∃ k : ℤ, n / 2 = k) ∨ ¬ ∃ k : ℤ, n = k` for a parameter `n`. -/
theorem cond_even {s : String} : CondF Interp.real PowerExt.real A (.or
    (.int (.app2 .mul (.var s) (.pow (.int 2) (.int (-1))))) (.nint (.var s))) ↔
      (∃ k : ℤ, A s * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, A s = k := by
  rw [cond_or, cond_int, cond_nint, def_var, true_and, (def_bin _ _).2, def_inv, def_var, def_int]
  simp only [evalF, casts, pow_eq, Real.rpow_neg_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    true_and, and_true]

/-- Two conditions `d ∨ a < 0` and `d ∨ 0 < b`. -/
theorem cond_pair {d : Cond} {a b : String} :
    CondF Interp.real PowerExt.real A (.or d (.gt (.int 0) (.var a))) ∧
      CondF Interp.real PowerExt.real A (.or d (.gt (.var b) (.int 0))) ↔
        CondF Interp.real PowerExt.real A d ∨ A a < 0 ∧ 0 < A b := by
  simp only [cond_or, cond_gt, def_var, def_int, evalF, Int.cast_zero, true_and]
  exact or_and_left.symm

/-- `n` is not an odd integer, or `p` is an integer. -/
theorem cond_even_or {n p : String} : CondF Interp.real PowerExt.real A (.or (.or
    (.int (.app2 .mul (.var n) (.pow (.int 2) (.int (-1))))) (.nint (.var n))) (.int (.var p))) ↔
      ((∃ k : ℤ, A n * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, A n = k) ∨ ∃ k : ℤ, A p = k := by
  rw [cond_or, cond_even, cond_int, def_var, true_and]
  rfl

/-- `n` is not an odd integer, or `m` is not an integer, or `p` is an integer. -/
theorem cond_even_or₂ {m n p : String} : CondF Interp.real PowerExt.real A (.or (.or
    (.int (.app2 .mul (.var n) (.pow (.int 2) (.int (-1))))) (.nint (.var n)))
      (.or (.nint (.var m)) (.int (.var p)))) ↔
        ((∃ k : ℤ, A n * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, A n = k) ∨ (¬ ∃ k : ℤ, A m = k) ∨
          ∃ k : ℤ, A p = k := by
  rw [cond_or, cond_even, cond_or, cond_int, cond_nint, def_var, def_var, true_and, true_and]
  rfl

/-- `x ^ n` can be the base of the power `p` where `(a + b x ^ n) ^ p` has a value. -/
theorem quotient_base (h : 0 < v ^ n ∨ (∃ k : ℤ, p = k) ∨ a < 0 ∧ 0 < b) (hv : v ^ n ≠ 0)
    (hQ : 0 < a + b * v ^ n ∨ a + b * v ^ n ≠ 0 ∧ ∃ k : ℤ, p = k) :
    0 < v ^ n ∨ v ^ n ≠ 0 ∧ ∃ k : ℤ, p = k := by
  by_cases hp : ∃ k : ℤ, p = k
  · exact .inr ⟨hv, hp⟩
  have hQ := pos_of_not_int hp hQ
  rcases h with h | h | ⟨ha, hb⟩
  · exact .inl h
  · exact absurd h hp
  · by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos hb.le h.1]

/-- For an odd integer `n`, `x ^ n < 0 < a + b x ^ n` at some `x`, unless `a < 0 < b`. -/
theorem exists_neg_quotient (hn : ¬ ((∃ k : ℤ, n * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, n = k)) (ha : a ≠ 0)
    (hb : b ≠ 0 ∨ 0 < a) (hab : ¬ (a < 0 ∧ 0 < b)) :
    ∃ v : ℝ, v ≠ 0 ∧ v ^ n < 0 ∧ 0 < a + b * v ^ n := by
  push Not at hn
  obtain ⟨h₁, j, rfl⟩ := hn
  have hj : Odd j := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨i, rfl⟩
    exact h₁ i (by push_cast; ring)
  have hj₀ : (j : ℝ) ≠ 0 := by
    rintro h
    have : j = 0 := by exact_mod_cast h
    subst this
    exact absurd hj (by decide)
  have key (s : ℝ) (hs : 0 < s) (h : 0 < a - b * s) :
      ∃ v : ℝ, v ≠ 0 ∧ v ^ (j : ℝ) < 0 ∧ 0 < a + b * v ^ (j : ℝ) := by
    have e : (-(s ^ (j : ℝ)⁻¹)) ^ (j : ℝ) = -s := by
      rw [Real.rpow_intCast, hj.neg_zpow, ← Real.rpow_intCast, Real.rpow_inv_rpow hs.le hj₀]
    refine ⟨-(s ^ (j : ℝ)⁻¹), neg_ne_zero.2 (Real.rpow_pos_of_pos hs _).ne', ?_, ?_⟩ <;> rw [e] <;>
      linarith
  obtain rfl | hb0 := eq_or_ne b 0
  · exact key 1 one_pos (by simpa using hb)
  rcases lt_or_gt_of_ne hb0 with hb | hb
  · refine key ((|a| + 1) * (-b)⁻¹) (mul_pos (by positivity) (inv_pos.2 (neg_pos.2 hb))) ?_
    have : b * ((|a| + 1) * (-b)⁻¹) = -(|a| + 1) := by
      field_simp
    rw [this]
    linarith [neg_abs_le a]
  · have ha : 0 < a := (lt_or_gt_of_ne ha).resolve_left fun h => hab ⟨h, hb⟩
    refine key (a * (2 * b)⁻¹) (by positivity) ?_
    have : b * (a * (2 * b)⁻¹) = a / 2 := by
      field_simp
    rw [this]
    linarith

/-- The quotient is negative there. -/
theorem quotient_neg (h : v ^ n < 0) (hQ : 0 < a + b * v ^ n) :
    v ^ n * (a + b * v ^ n)⁻¹ < 0 := mul_neg_of_neg_of_pos h (inv_pos.2 hQ)

/-- The powers of the integrand have a value near such an `x`. -/
theorem eventually_quotient (hn : ¬ ((∃ k : ℤ, n * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, n = k)) (hv : v ≠ 0)
    (hQ : 0 < a + b * v ^ n) : ∀ᶠ w in 𝓝 v,
      w ≠ 0 ∧ (0 < w ∨ w ≠ 0 ∧ ∃ k : ℤ, n = k) ∧ 0 < a + b * w ^ n := by
  have hc : ContinuousAt (fun w : ℝ => a + b * w ^ n) v :=
    continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const v n (.inl hv)))
  filter_upwards [isOpen_ne.mem_nhds hv, hc.eventually (lt_mem_nhds hQ)] with w h₁ h₂
  exact ⟨h₁, .inr ⟨h₁, not_not.1 fun h => hn (.inr h)⟩, h₂⟩

end RealRule

end OSR.FractionalPower
