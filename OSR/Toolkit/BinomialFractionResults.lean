module

public import OSR.Toolkit.BinomialFractionSums
public import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section

/-! # `x^j / (a + b x^n)` as RUBI writes its partial fractions

The identities of `BinomialFractionSums`, solved for the integrand: the factors are
`(a n s^j)⁻¹` times powers of `r`, and `n` is read from the conditions `(n - 1) / 2 ∈ ℤ` or
`(n - 2) / 4 ∈ ℤ` together with `n > 0`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus Finset

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
  {P : FractionalPower.PowerExt I} {a b r s x n : 𝕜}

/-- `(n - 1) / 2` is an integer and `n > 0`: `n = 2 M + 1`. -/
theorem PolyLaws.odd_nat (L : PolyLaws I P) {k : ℤ} (h : (n + -1) * 2⁻¹ = k) (h0 : I.lt 0 n) :
    ∃ M : ℕ, n = ((2 * M + 1 : ℕ) : 𝕜) := by
  have h2 : (2 : 𝕜) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  have e : n = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination 2 * h - (n - 1) * h2
  have h1 := L.lt_intCast 0 (2 * k + 1) (by rwa [Int.cast_zero, ← e])
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
  exact ⟨M, by rw [e]; push_cast; rfl⟩

/-- `(n - 2) / 4` is an integer and `n > 0`: `n = 2 (2 M + 1)`. -/
theorem PolyLaws.twice_odd_nat (L : PolyLaws I P) {k : ℤ} (h : (n + -2) * 4⁻¹ = k)
    (h0 : I.lt 0 n) : ∃ M : ℕ, n = ((2 * (2 * M + 1) : ℕ) : 𝕜) := by
  have h2 : (4 : 𝕜) * 4⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
  have e : n = ((2 * (2 * k + 1) : ℤ) : 𝕜) := by
    push_cast
    linear_combination 4 * h - (n - 2) * h2
  have h1 := L.lt_intCast 0 (2 * (2 * k + 1)) (by rwa [Int.cast_zero, ← e])
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
  exact ⟨M, by rw [e]; push_cast; rfl⟩

omit [CharZero 𝕜] in
/-- With `s ≠ 0` and `a ≠ 0` the relation between `r` and `s` makes `r` nonzero. -/
theorem ne_zero_of_relation {N : ℕ} (hN : N ≠ 0) {a' : 𝕜} (ha : a' ≠ 0) (hs : s ≠ 0)
    (h : b * r ^ N = a' * s ^ N) : r ≠ 0 := by
  rintro rfl
  rw [zero_pow hN, mul_zero] at h
  exact mul_ne_zero ha (pow_ne_zero N hs) h.symm

omit [CharZero 𝕜] in
theorem frac_of_prod {c Q S N y : 𝕜} (hQ : Q ≠ 0) (hN : N ≠ 0) (h : c * Q * S = N * y) :
    y * Q⁻¹ = c * N⁻¹ * S := by
  rw [← div_eq_mul_inv, div_eq_iff hQ, show c * N⁻¹ * S * Q = N⁻¹ * (c * Q * S) by ring, h,
    ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

/-- `n = 2 M + 1` and `b r^n = a s^n`. -/
theorem odd_result (C : CosSums I) (M : ℕ) {j : ℕ} (hj : j < 2 * M + 1) (hr : r ≠ 0)
    (hs : s ^ j ≠ 0) (h : b * r ^ (2 * M + 1) = a * s ^ (2 * M + 1))
    (h0 : a + b * x ^ (2 * M + 1) ≠ 0) :
    let c : ℕ → ℤ → 𝕜 := fun k d => I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1))))
    a ≠ 0 ∧ r + s * x ≠ 0 ∧ (∀ k, r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0) ∧
      x ^ j * (a + b * x ^ (2 * M + 1))⁻¹ =
        -(-r) ^ (j + 1) * (a * (2 * M + 1) * s ^ j)⁻¹ * (r + s * x)⁻¹ +
          2 * r ^ (j + 1) * (a * (2 * M + 1) * s ^ j)⁻¹ *
            ∑ k ∈ range M, (r * c k j - s * c k (j + 1) * x) *
              (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ := by
  intro c
  obtain ⟨ha, h1, h2, h3⟩ := odd_binomial C M hj hr h h0
  have hn : (2 * (M : 𝕜) + 1) ≠ 0 := by exact_mod_cast (2 * M).succ_ne_zero
  refine ⟨ha, h1, h2, (frac_of_prod h0 (mul_ne_zero (mul_ne_zero ha hn) hs)
    (h3.trans (by rw [mul_pow]; ring))).trans ?_⟩
  rw [neg_pow r (j + 1)]
  ring

/-- `n = 2 M + 1` and `b r^n = -a s^n`. -/
theorem odd_result_neg (C : CosSums I) (M : ℕ) {j : ℕ} (hj : j < 2 * M + 1) (hr : r ≠ 0)
    (hs : s ^ j ≠ 0) (h : b * r ^ (2 * M + 1) = -a * s ^ (2 * M + 1))
    (h0 : a + b * x ^ (2 * M + 1) ≠ 0) :
    let c : ℕ → ℤ → 𝕜 := fun k d => I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1))))
    a ≠ 0 ∧ r - s * x ≠ 0 ∧ (∀ k, r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0) ∧
      x ^ j * (a + b * x ^ (2 * M + 1))⁻¹ =
        r ^ (j + 1) * (a * (2 * M + 1) * s ^ j)⁻¹ * (r - s * x)⁻¹ -
          2 * (-r) ^ (j + 1) * (a * (2 * M + 1) * s ^ j)⁻¹ *
            ∑ k ∈ range M, (r * c k j + s * c k (j + 1) * x) *
              (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ := by
  intro c
  have e0 : (-1 : 𝕜) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have e1 : (-s) ^ j = (-1) ^ j * s ^ j := neg_pow s j
  have hs' : (-s) ^ j ≠ 0 := e1 ▸ mul_ne_zero (pow_ne_zero j (by norm_num)) hs
  obtain ⟨ha, h1, h2, h3⟩ := odd_result (s := -s) C M hj hr hs'
    (by rw [Odd.neg_pow ⟨M, rfl⟩, h]; ring) h0
  have p : ∀ k, r ^ 2 - 2 * r * -s * c k 1 * x + (-s) ^ 2 * x ^ 2 =
      r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 := fun k => by ring
  have q : ∀ k, r * c k j - -s * c k (j + 1) * x = r * c k j + s * c k (j + 1) * x :=
    fun k => by ring
  have e2 : (a * (2 * M + 1) * (-s) ^ j)⁻¹ = (-1) ^ j * (a * (2 * M + 1) * s ^ j)⁻¹ := by
    rw [e1, show a * (2 * M + 1) * ((-1) ^ j * s ^ j) =
        (-1) ^ j * (a * (2 * M + 1) * s ^ j) by ring,
      mul_inv, inv_eq_of_mul_eq_one_left e0]
  refine ⟨ha, by rwa [neg_mul, ← sub_eq_add_neg] at h1, fun k => p k ▸ h2 k, h3.trans ?_⟩
  change _ * _ * _ + _ * _ * ∑ k ∈ range M, (r * c k j - -s * c k (j + 1) * x) *
    (r ^ 2 - 2 * r * -s * c k 1 * x + (-s) ^ 2 * x ^ 2)⁻¹ = _
  rw [sum_congr rfl fun k _ => by rw [p k, q k], e2, neg_mul s x, ← sub_eq_add_neg,
    neg_pow r (j + 1), pow_succ (-1 : 𝕜) j]
  linear_combination (r ^ (j + 1) * (a * (2 * M + 1) * s ^ j)⁻¹ * (r - s * x)⁻¹) * e0

/-- `n = 2 (2 M + 1)`, `j = 2 l`, and `b r^n = a s^n`. -/
theorem even_result_pos (C : CosSums I) (M : ℕ) {l : ℕ} (hl : l < 2 * M + 1) (hr : r ≠ 0)
    (hs : s ^ (2 * l) ≠ 0) (h : b * r ^ (2 * (2 * M + 1)) = a * s ^ (2 * (2 * M + 1)))
    (h0 : a + b * x ^ (2 * (2 * M + 1)) ≠ 0) :
    let c : ℕ → ℤ → 𝕜 := fun k d => I.cos (d * ((2 * k + 1) * (I.pi / (2 * (2 * M + 1)))))
    a ≠ 0 ∧ r ^ 2 + s ^ 2 * x ^ 2 ≠ 0 ∧
      (∀ k, r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0 ∧
        r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0) ∧
      x ^ (2 * l) * (a + b * x ^ (2 * (2 * M + 1)))⁻¹ =
        2 * (-1) ^ l * r ^ (2 * l + 2) * (a * (2 * (2 * M + 1)) * s ^ (2 * l))⁻¹ *
            (r ^ 2 + s ^ 2 * x ^ 2)⁻¹ +
          2 * r ^ (2 * l + 1) * (a * (2 * (2 * M + 1)) * s ^ (2 * l))⁻¹ * ∑ k ∈ range M,
            ((r * c k (2 * l) - s * c k (2 * l + 1) * x) *
                (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ +
              (r * c k (2 * l) + s * c k (2 * l + 1) * x) *
                (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹) := by
  intro c
  obtain ⟨ha, h1, h2, h3⟩ := even_binomial_pos C M hl hr h h0
  have hn : (2 * (M : 𝕜) + 1) ≠ 0 := by exact_mod_cast (2 * M).succ_ne_zero
  have h4 : (a * (2 * (2 * (M : 𝕜) + 1)) * s ^ (2 * l))⁻¹ =
      2⁻¹ * (a * (2 * M + 1) * s ^ (2 * l))⁻¹ := by
    rw [← mul_inv]
    congr 1
    ring
  refine ⟨ha, h1, h2, (frac_of_prod h0 (mul_ne_zero (mul_ne_zero ha hn) hs)
    (h3.trans (by rw [mul_pow]; ring))).trans ?_⟩
  rw [h4]
  ring

/-- `n = 2 (2 M + 1)`, `j = 2 l`, and `b r^n = -a s^n`. -/
theorem even_result_neg (C : CosSums I) (M : ℕ) {l : ℕ} (hl : l < 2 * M + 1) (hr : r ≠ 0)
    (hs : s ^ (2 * l) ≠ 0) (h : b * r ^ (2 * (2 * M + 1)) = -a * s ^ (2 * (2 * M + 1)))
    (h0 : a + b * x ^ (2 * (2 * M + 1)) ≠ 0) :
    let c : ℕ → ℤ → 𝕜 := fun k d => I.cos (d * ((2 * (k + 1)) * (I.pi / (2 * (2 * M + 1)))))
    a ≠ 0 ∧ r ^ 2 - s ^ 2 * x ^ 2 ≠ 0 ∧
      (∀ k, r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0 ∧
        r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0) ∧
      x ^ (2 * l) * (a + b * x ^ (2 * (2 * M + 1)))⁻¹ =
        2 * r ^ (2 * l + 2) * (a * (2 * (2 * M + 1)) * s ^ (2 * l))⁻¹ *
            (r ^ 2 - s ^ 2 * x ^ 2)⁻¹ +
          2 * r ^ (2 * l + 1) * (a * (2 * (2 * M + 1)) * s ^ (2 * l))⁻¹ * ∑ k ∈ range M,
            ((r * c k (2 * l) - s * c k (2 * l + 1) * x) *
                (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ +
              (r * c k (2 * l) + s * c k (2 * l + 1) * x) *
                (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹) := by
  intro c
  obtain ⟨ha, h1, h2, h3⟩ := even_binomial_neg C M hl hr h h0
  have hn : (2 * (M : 𝕜) + 1) ≠ 0 := by exact_mod_cast (2 * M).succ_ne_zero
  have h4 : (a * (2 * (2 * (M : 𝕜) + 1)) * s ^ (2 * l))⁻¹ =
      2⁻¹ * (a * (2 * M + 1) * s ^ (2 * l))⁻¹ := by
    rw [← mul_inv]
    congr 1
    ring
  refine ⟨ha, h1, h2, (frac_of_prod h0 (mul_ne_zero (mul_ne_zero ha hn) hs)
    (h3.trans (by rw [mul_pow]; ring))).trans ?_⟩
  rw [h4]
  ring

omit [CharZero 𝕜] in
/-- RUBI's angle `(2 k - 1) d π / n` at `k + 1`. -/
theorem odd_angle (k d p N : 𝕜) : (2 * (k + 1) + -1 * 1) * d * p * N⁻¹ =
    d * ((2 * k + 1) * (p / N)) := by
  ring

omit [CharZero 𝕜] in
/-- RUBI's angle `2 k d π / n` at `k + 1`. -/
theorem even_angle (k d p N : 𝕜) : 2 * (k + 1) * d * p * N⁻¹ = d * (2 * (k + 1) * (p / N)) := by
  ring

end OSR.Toolkit
