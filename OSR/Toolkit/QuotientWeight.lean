module

public import OSR.Toolkit.FreeFactor
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.RealTrigRule

@[expose] public section

/-!
# The substitution `y = x ^ n / (a + b x ^ n)` over ℝ

The rule takes out a factor `C x ^ m (x ^ n) ^ p / x ^ (m + n p)`, whose derivative is `0`.
-/

namespace OSR.FractionalPower.RealRule

open OSR OSR.Calculus Filter Topology

variable {a b C m n p r v P Q y : ℝ}

theorem hasDerivAt_rpow (hv : v ≠ 0) (p : ℝ) :
    HasDerivAt (fun w : ℝ => w ^ p) (p * v ^ p * v⁻¹) v :=
  (Real.hasDerivAt_rpow_const (.inl hv)).congr_deriv (by
    rw [Real.rpow_sub_one hv, div_eq_mul_inv, mul_assoc])

theorem hasDerivAt_weight (hv : v ≠ 0) (hP : v ^ n ≠ 0) (hr : v ^ r ≠ 0) (h : r = m + n * p) :
    HasDerivAt (fun w : ℝ => C * (w ^ m * (w ^ n) ^ p * (w ^ r)⁻¹)) 0 v := by
  have h₁ := (hasDerivAt_rpow hP p).comp v (hasDerivAt_rpow hv n)
  have h₂ := (((hasDerivAt_rpow hv m).mul h₁).mul ((hasDerivAt_rpow hv r).inv hr)).const_mul C
  refine h₂.congr_deriv ?_
  simp only [Function.comp, Pi.mul_apply, Pi.inv_apply]
  generalize (v ^ n) ^ p = A at *
  generalize v ^ n = B at *
  generalize v ^ r = D at *
  generalize v ^ m = E at *
  subst h
  field_simp
  ring

/-- `x ^ n > 0` where `n` is not an odd integer. -/
theorem even_pow_pos (h : (∃ k : ℤ, n * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, n = k)
    (hv : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, n = k) : 0 < v ^ n := by
  rcases h with h | h
  · rw [rpow_even h]
    exact Real.rpow_pos_of_pos (abs_pos.2 (hv.elim (fun h => h.ne') fun h => h.1)) _
  · exact Real.rpow_pos_of_pos (pos_of_not_int h hv) _

/-- `(P / Q) ^ p Q ^ p = P ^ p`. -/
theorem quotient_power (hP : 0 < P ∨ P ≠ 0 ∧ ∃ k : ℤ, p = k) (hQ : 0 < Q ∨ Q ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (P * Q⁻¹) ^ p * Q ^ p = P ^ p ∧ (0 < P * Q⁻¹ ∨ P * Q⁻¹ ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  have hP₀ : P ≠ 0 := hP.elim (fun h => h.ne') And.left
  have hQ₀ : Q ≠ 0 := hQ.elim (fun h => h.ne') And.left
  by_cases hp : ∃ k : ℤ, p = k
  · obtain ⟨k, rfl⟩ := hp
    refine ⟨?_, .inr ⟨mul_ne_zero hP₀ (inv_ne_zero hQ₀), k, rfl⟩⟩
    rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← mul_zpow,
      inv_mul_cancel_right₀ hQ₀]
  · have hP := pos_of_not_int hp hP
    have h := pos_of_not_int hp hQ
    exact ⟨by rw [← Real.mul_rpow (by positivity) h.le, inv_mul_cancel_right₀ h.ne'],
      .inl (by positivity)⟩

/-- `y ^ (K - p - 1)` for an integer `K`. -/
theorem rpow_int_sub {K q : ℝ} (hy : 0 < y ∨ y ≠ 0 ∧ ∃ k : ℤ, p = k) (hK : ∃ k : ℤ, K = k)
    (hq : q = K - p + -1) :
    (0 < y ∨ y ≠ 0 ∧ ∃ k : ℤ, q = k) ∧ y ^ q = y ^ K * (y ^ p)⁻¹ * y⁻¹ := by
  subst hq
  rcases hy with h | ⟨h, k, rfl⟩
  · refine ⟨.inl h, ?_⟩
    rw [Real.rpow_add h, Real.rpow_sub h, Real.rpow_neg_one, div_eq_mul_inv]
  · obtain ⟨j, rfl⟩ := hK
    have e : (j : ℝ) - k + -1 = (j - k - 1 : ℤ) := by
      push_cast
      ring
    refine ⟨.inr ⟨h, _, e⟩, ?_⟩
    rw [e, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, zpow_sub_one₀ h, zpow_sub₀ h,
      div_eq_mul_inv]

/-- `(x ^ n) ^ K = x ^ (m + n p) x` for the integer `K = (m + 1) / n + p`. -/
theorem rpow_rpow_int (hv : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, n = k) (hn : n ≠ 0)
    (hK : ∃ k : ℤ, (m + 1) * n⁻¹ + p = k) :
    (0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, m + n * p = k) ∧
      (v ^ n) ^ ((m + 1) * n⁻¹ + p) = v ^ (m + n * p) * v := by
  have e : n * ((m + 1) * n⁻¹ + p) = m + n * p + 1 := by
    field_simp
    ring
  rcases hv with h | ⟨h, j, rfl⟩
  · exact ⟨.inl h, by rw [← Real.rpow_mul h.le, e, Real.rpow_add_one h.ne']⟩
  · obtain ⟨k, hk⟩ := hK
    rw [hk] at e
    have e' : m + j * p = (j * k - 1 : ℤ) := by
      push_cast
      linarith
    refine ⟨.inr ⟨h, _, e'⟩, ?_⟩
    rw [hk, e', Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← zpow_mul,
      ← zpow_add_one₀ h, sub_add_cancel]

theorem hasStrictDerivAt_quotient (hv : v ≠ 0) (hQ : a + b * v ^ n ≠ 0) :
    HasStrictDerivAt (fun w => w ^ n * (a + b * w ^ n)⁻¹)
      (n * v ^ n * v⁻¹ * a * ((a + b * v ^ n) ^ 2)⁻¹) v := by
  have h₁ : HasStrictDerivAt (fun w : ℝ => w ^ n) (n * v ^ n * v⁻¹) v :=
    (Real.hasStrictDerivAt_rpow_const (.inl hv)).congr_deriv (by
      rw [Real.rpow_sub_one hv, div_eq_mul_inv, mul_assoc])
  have h₂ : HasStrictDerivAt (fun w => (a + b * w ^ n)⁻¹) _ v :=
    (hasStrictDerivAt_inv hQ).comp v ((h₁.const_mul b).const_add a)
  refine (h₁.mul h₂).congr_deriv ?_
  field_simp
  ring

end OSR.FractionalPower.RealRule
