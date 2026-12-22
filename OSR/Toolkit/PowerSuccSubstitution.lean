module

public import OSR.Toolkit.CarriedIntegrand

@[expose] public section

/-!
# The substitution `y = x ^ (m + 1)`

`antiderivSubstHoldsF_power_succ` proves `∫ F dx = (1/(m + 1)) · (∫ H dy)[y = x ^ (m + 1)]` where
`F = H(x ^ (m + 1)) · x ^ m`.  The other powers `x ^ j` of `F` have `j / (m + 1)` an integer.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {A B env : String → 𝕜} {v : 𝕜}
  {x n m j : String} {F H p : Expr}

/-- The factor `x ^ m` that the substitution takes out. -/
theorem eval_power_self (hmx : m ≠ x := by decide) :
    evalF I P (Function.update env x v) (.pow (.var x) (.var m)) = P.pow v (env m) := by
  simp [evalF, hmx]

/-- The value of a condition `e / (m + 1) ∈ ℤ`. -/
theorem PowerCalc.int_over_succ (K : PowerCalc I P) {e : Expr}
    (h : CondF I P env (.int (.app2 .mul e (.pow (.app2 .add (.var m) (.int 1)) (.int
      (-1)))))) :
    env m + 1 ≠ 0 ∧ ∃ k : ℤ, evalF I P env e = (env m + 1) * k := by
  obtain ⟨⟨-, d⟩, k, hk⟩ := h
  have h0 : env m + 1 ≠ 0 := by
    obtain ⟨-, -, ⟨-, i, hi, h⟩ | h⟩ := d
    · simp [evalF] at hi
      subst hi
      simpa [evalF] using h (by norm_num)
    · simpa [evalF] using K.ne_zero _ _ h
  have hk := (I.toInt?_eq _ _).1 hk
  simp only [evalF, Int.cast_one, Int.cast_neg, K.pow_neg_one] at hk
  exact ⟨h0, k, by rw [← hk]; field_simp⟩

theorem ne_neg_one (h : CondF I P env (.ne (.var m) (.int (-1)))) : env m + 1 ≠ 0 := by
  have : env m ≠ -1 := by simpa [CondF, DefinedF, evalF] using h
  exact fun h => this (eq_neg_of_add_eq_zero_left h)

/-- `j = 2 n` is a multiple of `m + 1` if `n` is. -/
theorem PowerCalc.succ_two (_ : PowerCalc I P)
    (h : env m + 1 ≠ 0 ∧ ∃ k : ℤ, evalF I P env (.var n) = (env m + 1) * k)
    (hj : CondF I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n)))) :
    env m + 1 ≠ 0 ∧ ∃ k : ℤ, env j = (env m + 1) * k := by
  obtain ⟨h0, k, hk⟩ := h
  have hj : env j = 2 * env n := by simpa [evalF] using hj.2.2
  exact ⟨h0, 2 * k, by rw [hj, show env n = _ from hk]; push_cast; ring⟩

theorem PowerCalc.eval_two (_ : PowerCalc I P) {w : 𝕜}
    (hj : CondF I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n)))) (hnx : n ≠ x := by decide) :
    evalF I P (Function.update env x w) (.app2 .mul (.int 2) (.var n)) = env j := by
  have hj : env j = 2 * env n := by simpa [evalF] using hj.2.2
  simp [evalF, hnx, hj]

/-- `j` is a multiple of `m + 1` if `n` is and `j / n` is an integer. -/
theorem PowerCalc.succ_ratio (K : PowerCalc I P)
    (h : env m + 1 ≠ 0 ∧ ∃ k : ℤ, evalF I P env (.var n) = (env m + 1) * k)
    (hj : CondF I P env (.int (.app2 .mul (.var j) (.pow (.var n) (.int (-1)))))) :
    env m + 1 ≠ 0 ∧ ∃ k : ℤ, env j = (env m + 1) * k := by
  obtain ⟨h0, k, hk⟩ := h
  have hn := K.ne_zero_of_div hj
  obtain ⟨-, i, hi⟩ := hj
  have hi := (I.toInt?_eq _ _).1 hi
  simp only [evalF, Int.cast_one, Int.cast_neg, K.pow_neg_one] at hi hk
  refine ⟨h0, k * i, ?_⟩
  have : env j = env n * i := by rw [← hi]; field_simp
  rw [this, hk]
  push_cast
  ring

/-- `x ^ (m + 1) = y`. -/
theorem Agree.power_succ_self (hmx : m ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x (P.pow v (env m + 1)))
      (.pow (.var x) (.app2 .add (.var m) (.int 1))) (.var x) :=
  fun _ => ⟨trivial, by simp [evalF, hmx]⟩

/-- `x ^ j = y ^ (p / (m + 1))`, where `p` is another way to write `j`. -/
theorem Agree.power_over (K : PowerCalc I P) (A : PowerAlg I P)
    (hv : P.powDefined v (env m + 1))
    (hk : env m + 1 ≠ 0 ∧ ∃ k : ℤ, env j = (env m + 1) * k)
    (hd : DefinedF I P (Function.update env x (P.pow v (env m + 1))) p)
    (hp : evalF I P (Function.update env x (P.pow v (env m + 1))) p = env j)
    (hjx : j ≠ x := by decide) (hmx : m ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x (P.pow v (env m + 1)))
      (.pow (.var x) (.var j)) (.pow (.var x) (.app2 .mul p (.pow (.app2 .add (.var m)
        (.int 1)) (.int (-1))))) := by
  intro _
  obtain ⟨h0, k, hk⟩ := hk
  have h := (A.mul_int v _ k hv).2
  have d := K.int_defined _ k (A.ne_zero _ _ hv)
  have e : (env m + 1) * k * (env m + 1)⁻¹ = k := by field_simp
  refine ⟨⟨trivial, ⟨hd, ⟨trivial, trivial⟩, trivial, .inl ⟨rfl, -1, by simp [evalF], fun _ => ?_⟩⟩,
    .inr ?_⟩, ?_⟩
  · simpa [evalF, hmx] using h0
  · simp only [evalF, hp, hk, Function.update_self, Function.update_of_ne hmx, Int.cast_one,
      Int.cast_neg, K.pow_neg_one, e]
    exact d
  · simp only [evalF, hp, hk, Function.update_self, Function.update_of_ne hmx,
      Function.update_of_ne hjx, Int.cast_one, Int.cast_neg, K.pow_neg_one, e, K.pow_int, h]

/-- `∫ F dx = (1/(m + 1)) · (∫ H dy)[y = x ^ (m + 1)]`, where `F = H(x ^ (m + 1)) · x ^ m`. -/
theorem antiderivSubstHoldsF_power_succ (K : PowerCalc I P) (A : PowerAlg I P) (m : String)
    {x N : String} {cs : List Cond} {F H : Expr}
    (ho : (Expr.pow (.var x) (.var m)).occurs F = true)
    (hm : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env m + 1 ≠ 0)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ v, P.powDefined v (env m + 1) →
      Carry I P (P.pow v (env m)) (Function.update env x v)
        (Function.update env x (P.pow v (env m + 1))) F H)
    (hmx : m ≠ x := by decide) (hNx : N ≠ x := by decide) (hmN : m ≠ N := by decide) :
    AntiderivSubstHoldsF I P x cs F
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var m) (.int 1)) (.int (-1))))
        (.var N)) [(N, H)]
      [(N, .pow (.var x) (.app2 .add (.var m) (.int 1)))] := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hd =>
    ⟨(env m + 1)⁻¹, (env m + 1) * P.pow t (env m), ?_⟩
  have hm0 := hm env hcs
  have hp : ∀ v, DefinedF I P (Function.update env x v) F → P.powDefined v (env m) := fun v hv => by
    simpa [DefinedF, evalF, hmx] using (definedF_of_occurs rfl F ho).1 hv
  have hs : ∀ v, P.powDefined v (env m) → P.powDefined v (env m + 1) := fun v hv =>
    K.defined_of_eq 1 hv (by push_cast; ring)
  have hv : ∀ v, evalF I P (Function.update env x v) (.pow (.var x) (.app2 .add (.var m) (.int 1)))
    =
      P.pow v (env m + 1) := fun v => by simp [evalF, hmx]
  have ht := hp t hd.self_of_nhds
  have hsd := K.hasStrictDerivAt (hs t ht)
  rw [add_sub_cancel_right] at hsd
  simp only [hv]
  refine ⟨hd.mono fun v hv => ?_, hsd, mul_ne_zero hm0 (A.ne_zero _ _ ht),
    hd.mono fun v hv => (h env hcs v (hs v (hp v hv)) hv).1, ?_, fun Φ v => ?_⟩
  · simpa [DefinedF, evalF, hmx] using hs v (hp v hv)
  · rw [(h env hcs t (hs t ht) hd.self_of_nhds).2]
    field_simp
  · simp [DefinedF, evalF, substEnvF, substAtF, hmx, hNx, hmN, hm0, K.pow_neg_one]

end OSR.FractionalPower
