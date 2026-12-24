module

public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.General
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.MathlibImports

/-! # A factor that is constant near each point, with absolute values

Over ℝ the rule `∫ u Q ^ p = C ∫ u V ^ p`, where `Q` is a constant times `V`, has no value where
`V < 0` and `p` is not an integer.  With `|V|` for `V` it has a value wherever the integrand has one.

* `Laws.reduction_value`: near each point the factor is a number `K`, and `K` times the new integrand
  is the old one.
* `Laws.same_integral`: two integrands with the same values, under the conditions of a rule.
* `rpow_near`: near a point where it has a value, `q ^ p` is a number times `|q| ^ p`.
* `log_rpow_of_defined`, `rpow_mul_of_defined`, `rpow_add_of_defined`: powers of a negative number
  with integer exponents and powers of a positive number, together. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- **A factor that is constant near each point.**  Near each point `t` where the integrand is
defined, the factor `C` is the number `K`, and `K H` is the integrand. -/
theorem Laws.reduction_value {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    [CharZero 𝕜] (L : Laws I P) {cs : List Cond} {F C H : Expr}
    {n : String} (hn : n ≠ "x" ∧ holeFree [n] C = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜,
      Dom I P (Function.update env "x" t) F → ∃ K : 𝕜, ∀ᶠ x in 𝓝 t,
        Dom I P (Function.update env "x" x) F →
          Doms I P (Function.update env "x" x) [(n, H)] ∧ Dom I P (Function.update env "x" x) C ∧
            val I P (Function.update env "x" x) C = K ∧
              K * val I P (Function.update env "x" x) H = val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  intro env hc t hF
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hF' : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F :=
    hF.mono fun v hv => (L.read _ _).2.1 hv
  obtain ⟨K, hK⟩ := h env (hc' cs hc) t hF'.self_of_nhds
  have hA := hF'.and hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hA.mono fun v hv => (L.read _ _).2.2 (hv.2 hv.1).1.1
  refine ⟨hA.mono fun v hv => (L.read_mul_hole hn env Φ v).2 (hv.2 hv.1).2.1, ?_⟩
  have hd := (hΦ (n, H) (by simp)).const_mul K
  have hf : (fun v => evalF I P (recEnv env [n] Φ "x" v) (.app2 .mul C (.var n))) =ᶠ[𝓝 t]
      fun v => K * Φ n v := hA.mono fun v hv => by
    show evalF I P (recEnv env [n] Φ "x" v) (.app2 .mul C (.var n)) = _
    rw [(L.read_mul_hole hn env Φ v).1, (hv.2 hv.1).2.2.1]
  refine (hd.congr_of_eventuallyEq hf).congr_deriv ?_
  have ht := hA.self_of_nhds
  simp only []
  rw [(L.read _ _).1, (L.read _ _).1]
  exact (ht.2 ht.1).2.2.2

/-- `∫ F = ∫ H` if the conditions make `H` defined where `F` is, with the same value. -/
theorem Laws.same_integral {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {cs : List Cond} {F H : Expr} {n : String} (hn : n ≠ "x")
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜, Dom I P (Function.update env "x" x) F →
      Dom I P (Function.update env "x" x) H ∧
        val I P (Function.update env "x" x) H = val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F (.var n) [(n, H)] := by
  intro env hc t hF
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hH : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) H ∧
      evalF I P (Function.update env "x" v) H = evalF I P (Function.update env "x" v) F :=
    hF.mono fun v hv => by
      obtain ⟨h1, h2⟩ := h env (hc' cs hc) v ((L.read _ _).2.1 hv)
      exact ⟨(L.read _ _).2.2 h1, by rw [(L.read _ _).1, (L.read _ _).1, h2]⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · rw [List.mem_singleton.1 hi]
    exact hH.mono fun v hv => hv.1
  · have hd := hΦ _ (List.mem_singleton.2 rfl)
    refine ⟨.of_forall fun _ => trivial, ?_⟩
    rw [← hH.self_of_nhds.2]
    simpa [evalF, recEnv, hn] using hd

/-- The logarithm of a power that has a value. -/
theorem log_rpow_of_defined {x n : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k) :
    Real.log (x ^ n) = n * Real.log x := by
  rcases h with h | ⟨-, k, rfl⟩
  · exact Real.log_rpow h n
  · rw [Real.rpow_intCast, Real.log_zpow]

/-- The logarithm of a power with a natural number, written as a real number `c`. -/
theorem log_pow_of {x L c : ℝ} {n : ℕ} (hc : (n : ℝ) = c) (h : Real.log x = L) :
    Real.log (x ^ n) = c * L := by rw [Real.log_pow, hc, h]

theorem rpow_ne_zero_of_defined {x n : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k) : x ^ n ≠ 0 := by
  rcases h with h | ⟨h, k, rfl⟩
  · exact (Real.rpow_pos_of_pos h n).ne'
  · rw [Real.rpow_intCast]
    exact zpow_ne_zero k h

theorem ne_zero_of_defined {x n : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k) : x ≠ 0 :=
  h.elim (fun h => h.ne') fun h => h.1

/-- `x ^ (m n) = (x ^ n) ^ m`, for an integer `m`. -/
theorem rpow_mul_of_defined {x n : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k) (m : ℤ) :
    (0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m * n = k) ∧ x ^ (m * n) = (x ^ n) ^ m := by
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨.inl h, by rw [mul_comm, Real.rpow_mul h.le, Real.rpow_intCast]⟩
  · refine ⟨.inr ⟨h, m * k, by push_cast; ring⟩, ?_⟩
    rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, mul_comm, zpow_mul]

/-- `x ^ (n + m) = x ^ n x ^ m`. -/
theorem rpow_add_of_defined {x n m : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k)
    (h' : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m = k) :
    (0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n + m = k) ∧ x ^ (n + m) = x ^ n * x ^ m := by
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨.inl h, Real.rpow_add h _ _⟩
  · rcases h' with h' | ⟨-, l, rfl⟩
    · exact ⟨.inl h', Real.rpow_add h' _ _⟩
    · refine ⟨.inr ⟨h, k + l, by push_cast; ring⟩, ?_⟩
      rw [← Int.cast_add, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ h]

/-- A power of `|v|`, through the logarithm. -/
theorem abs_rpow_eq_exp {v : ℝ} (h : v ≠ 0) (y : ℝ) : |v| ^ y = Real.exp (Real.log v * y) := by
  rw [Real.rpow_def_of_pos (abs_pos.2 h), Real.log_abs]

/-- Near a point where `q ^ p` has a value, it is `|q| ^ p` times a number: the number is not 1 only
where `q` is negative and `p` is an odd integer. -/
theorem rpow_near {q : ℝ → ℝ} {p t : ℝ} (hq : ContinuousAt q t) (h : 0 < q t ∨ q t ≠ 0 ∧ ∃ k : ℤ, p = k) :
    ∃ s : ℝ, ∀ᶠ x in 𝓝 t, q x ≠ 0 ∧ q x ^ p = s * |q x| ^ p := by
  rcases lt_or_gt_of_ne (h.elim (fun h => h.ne') fun h => h.1) with h0 | h0
  · obtain ⟨-, k, rfl⟩ := h.resolve_left h0.not_gt
    refine ⟨(-1) ^ k, (hq.eventually_lt_const h0).mono fun x hx => ⟨hx.ne, ?_⟩⟩
    rw [Real.rpow_intCast, Real.rpow_intCast, abs_of_neg hx, ← mul_zpow, neg_one_mul, neg_neg]
  · exact ⟨1, (hq.eventually_const_lt h0).mono fun x hx => ⟨hx.ne', by rw [abs_of_pos hx, one_mul]⟩⟩

/-- `x ^ y` for an integer combination `y = i n + j m + k` of two exponents that have a value. -/
theorem rpow_combination {x n m y : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k)
    (h' : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m = k) (i j k : ℤ) (hy : y = i * n + j * m + k) :
    (0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, y = k) ∧ x ^ y = (x ^ n) ^ i * (x ^ m) ^ j * x ^ k := by
  obtain ⟨a, a'⟩ := rpow_mul_of_defined h i
  obtain ⟨b, b'⟩ := rpow_mul_of_defined h' j
  obtain ⟨c, c'⟩ := rpow_add_of_defined a b
  have d : 0 < x ∨ x ≠ 0 ∧ ∃ l : ℤ, (k : ℝ) = l := .inr ⟨ne_zero_of_defined h, k, rfl⟩
  obtain ⟨e, e'⟩ := rpow_add_of_defined c d
  subst hy
  exact ⟨e, by rw [e', c', a', b', Real.rpow_intCast]⟩

/-- The base of a square root that is not 0. -/
theorem pos_of_sqrt {u : ℝ} (h : √u ≠ 0) : 0 < u := Real.sqrt_ne_zero'.1 h

/-- `a + b X + c X ^ 2` as a product, with `S ^ 2 = b ^ 2 - 4 a c`. -/
theorem quadratic_by_roots {a b c S X : ℝ} (hS : S ^ 2 = b ^ 2 - 4 * a * c) (ha : a ≠ 0)
    (hc : c ≠ 0) : b + S ≠ 0 ∧ b + -1 * S ≠ 0 ∧
      a + b * X + c * X ^ 2 =
        a * ((1 + 2 * c * X * (b + S)⁻¹) * (1 + 2 * c * X * (b + -1 * S)⁻¹)) := by
  have h : (b + S) * (b + -1 * S) = 4 * (a * c) := by linear_combination -hS
  have h0 : (b + S) * (b + -1 * S) ≠ 0 := h ▸ mul_ne_zero (by norm_num) (mul_ne_zero ha hc)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
  refine ⟨h1, h2, ?_⟩
  have e : (1 + 2 * c * X * (b + S)⁻¹) * (1 + 2 * c * X * (b + -1 * S)⁻¹) =
      ((b + S) * (b + -1 * S) + 4 * b * c * X + 4 * c ^ 2 * X ^ 2) *
        ((b + S) * (b + -1 * S))⁻¹ := by
    have hu := mul_inv_cancel₀ h1
    have hv := mul_inv_cancel₀ h2
    rw [mul_inv]
    linear_combination (-1 - 2 * c * X * (b + -1 * S)⁻¹) * hu +
      (-((b + S) * (b + S)⁻¹) - 2 * c * X * (b + S)⁻¹) * hv
  rw [e, h]; field_simp

theorem realWith_pow_eq (E : Ext ℝ) (u p : ℝ) : (PowerExt.realWith E).pow u p = u ^ p := rfl

theorem realWith_powDefined_iff (E : Ext ℝ) (u p : ℝ) :
    (PowerExt.realWith E).powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k :=
  real_powDefined_iff u p

theorem withExt_abs (E : Ext ℝ) (u : ℝ) : (Interp.real.withExt E).fn .abs u = |u| := rfl

theorem withExt_abs_defined (E : Ext ℝ) (u : ℝ) :
    (Interp.real.withExt E).fnDefined .abs u ↔ True := Iff.rfl

end OSR.Toolkit
