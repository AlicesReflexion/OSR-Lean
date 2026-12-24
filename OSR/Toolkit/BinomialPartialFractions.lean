module

public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-! # Partial fractions of `x^m / (a + b x^n)` with cosines

For `n = 2 M + 1` or `n = 2 (2 M + 1)`, `1 + σ y ^ n` with `σ = ±1` has the quadratic factors
`1 - 2 y cos θ + y ^ 2`.  Multiplied by `1 + σ y ^ n`, a term of the partial fractions is
`∑ i < n, y ^ i cos ((i - m) θ)` (`Cosines.term`), and a sum of these cosines over the `θ` is known
(`CosSums`).  `odd_fractions` and `even_fractions` are the resulting identities. -/

namespace OSR.Toolkit

open OSR OSR.Calculus Finset

/-! ### Sums of cosines -/

theorem sin_mul_sum_odd (M : ℕ) (β : ℝ) :
    2 * Real.sin β * ∑ k ∈ range M, Real.cos ((2 * k + 1) * β) = Real.sin (2 * M * β) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    rw [show 2 * ((M : ℝ) + 1) * β = (2 * M + 1) * β + β by ring,
      show 2 * (M : ℝ) * β = (2 * M + 1) * β - β by ring, Real.sin_add, Real.sin_sub]
    ring

theorem sin_mul_sum_even (M : ℕ) (β : ℝ) :
    2 * Real.sin β * ∑ k ∈ range M, Real.cos (2 * (k + 1) * β) =
      Real.sin ((2 * M + 1) * β) - Real.sin β := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    rw [show (2 * ((M : ℝ) + 1) + 1) * β = 2 * (M + 1) * β + β by ring,
      show (2 * (M : ℝ) + 1) * β = 2 * (M + 1) * β - β by ring, Real.sin_add, Real.sin_sub]
    ring

theorem sin_ne_zero_of_lt (M : ℕ) (d : ℤ) (h0 : d ≠ 0) (h : |d| < 2 * M + 1) :
    Real.sin (d * (Real.pi / (2 * M + 1))) ≠ 0 := by
  intro h1
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h1
  have hN : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (j : ℝ) * (2 * M + 1) = d := by
    field_simp at hj
    exact hj
  have h3 : j * (2 * M + 1) = d := by exact_mod_cast h2
  exact h0 (Int.eq_zero_of_abs_lt_dvd ⟨j, by rw [← h3]; ring⟩ h)

theorem sum_cos_odd (M : ℕ) (d : ℤ) (h0 : d ≠ 0) (h : |d| < 2 * M + 1) :
    2 * ∑ k ∈ range M, Real.cos ((2 * k + 1) * (d * (Real.pi / (2 * M + 1)))) = -(-1) ^ d := by
  have h1 := sin_ne_zero_of_lt M d h0 h
  have h2 := sin_mul_sum_odd M (d * (Real.pi / (2 * M + 1)))
  have hN : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  rw [show 2 * (M : ℝ) * (d * (Real.pi / (2 * M + 1))) =
    d * Real.pi - d * (Real.pi / (2 * M + 1)) by field_simp; ring, Real.sin_int_mul_pi_sub] at h2
  exact mul_left_cancel₀ h1 (by linear_combination h2)

theorem sum_cos_even (M : ℕ) (d : ℤ) (h0 : d ≠ 0) (h : |d| < 2 * M + 1) :
    2 * ∑ k ∈ range M, Real.cos (2 * (k + 1) * (d * (Real.pi / (2 * M + 1)))) = -1 := by
  have h1 := sin_ne_zero_of_lt M d h0 h
  have h2 := sin_mul_sum_even M (d * (Real.pi / (2 * M + 1)))
  have hN : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  rw [show (2 * (M : ℝ) + 1) * (d * (Real.pi / (2 * M + 1))) = d * Real.pi by field_simp,
    Real.sin_int_mul_pi] at h2
  exact mul_left_cancel₀ h1 (by linear_combination h2)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The cosine of a domain: what the partial fractions need. -/
structure CosSums (I : Interp 𝕜) : Prop where
  zero : I.cos 0 = 1
  neg : ∀ u, I.cos (-u) = I.cos u
  add : ∀ u v, I.cos (u + v) + I.cos (u - v) = 2 * I.cos v * I.cos u
  pi : ∀ (j : ℤ) u, I.cos (u + j * I.pi) = (-1) ^ j * I.cos u
  odd : ∀ (M : ℕ) (d : ℤ), d ≠ 0 → |d| < 2 * M + 1 →
    2 * ∑ k ∈ range M, I.cos ((2 * k + 1) * (d * (I.pi / (2 * M + 1)))) = -(-1) ^ d
  even : ∀ (M : ℕ) (d : ℤ), d ≠ 0 → |d| < 2 * M + 1 →
    2 * ∑ k ∈ range M, I.cos (2 * (k + 1) * (d * (I.pi / (2 * M + 1)))) = -1

theorem CosSums.real (E : Ext ℝ) : CosSums (Interp.real.withExt E) where
  zero := Real.cos_zero
  neg := Real.cos_neg
  add u v := by
    change Real.cos (u + v) + Real.cos (u - v) = 2 * Real.cos v * Real.cos u
    rw [Real.cos_add, Real.cos_sub]; ring
  pi j u := Real.cos_add_int_mul_pi u j
  odd := sum_cos_odd
  even := sum_cos_even

theorem CosSums.complex (E : Ext ℂ) : CosSums (Interp.complex.withExt E) where
  zero := Complex.cos_zero
  neg := Complex.cos_neg
  add u v := by
    change Complex.cos (u + v) + Complex.cos (u - v) = 2 * Complex.cos v * Complex.cos u
    rw [Complex.cos_add, Complex.cos_sub]; ring
  pi j u := j.cast_negOnePow ℂ ▸ Complex.cos_antiperiodic.add_int_mul_eq j
  odd M d h0 h := by
    have := congrArg (fun z : ℝ => (z : ℂ)) (sum_cos_odd M d h0 h)
    push_cast at this
    exact this
  even M d h0 h := by
    have := congrArg (fun z : ℝ => (z : ℂ)) (sum_cos_even M d h0 h)
    push_cast at this
    exact this

/-! ### One term -/

/-- The values `c d = cos (d θ)` for one `θ` with `cos ((n + d) θ) = -σ cos (d θ)`. -/
structure Cosines (c : ℤ → 𝕜) (n : ℕ) (σ : 𝕜) : Prop where
  zero : c 0 = 1
  neg : ∀ d, c (-d) = c d
  step : ∀ d, c (d + 1) + c (d - 1) = 2 * c 1 * c d
  period : ∀ d, c (n + d) = -σ * c d

theorem CosSums.cosines {I : Interp 𝕜} (C : CosSums I) (θ : 𝕜) (n : ℕ) (j : ℤ)
    (h : n * θ = j * I.pi) : Cosines (fun d => I.cos (d * θ)) n (-(-1) ^ j) where
  zero := by simp [C.zero]
  neg d := by rw [← C.neg]; push_cast; congr 1; ring
  step d := by
    have := C.add (d * θ) θ
    push_cast
    rw [show ((d : 𝕜) + 1) * θ = d * θ + θ by ring, show ((d : 𝕜) - 1) * θ = d * θ - θ by ring, this,
      one_mul]
  period d := by
    push_cast
    rw [show ((n : 𝕜) + d) * θ = d * θ + j * I.pi by rw [← h]; ring, C.pi, neg_neg]

namespace Cosines

variable {c : ℤ → 𝕜} {n : ℕ} {σ : 𝕜}

theorem term (h : Cosines c n σ) (y : 𝕜) (j : ℤ) :
    (1 - 2 * y * c 1 + y ^ 2) * ∑ i ∈ range n, y ^ i * c (i - j) =
      (1 + σ * y ^ n) * (c j - y * c (j + 1)) := by
  have key : ∀ N : ℕ, (1 - 2 * y * c 1 + y ^ 2) * ∑ i ∈ range N, y ^ i * c (i - j) =
      c j - y * c (j + 1) - y ^ N * c (N - j) + y ^ (N + 1) * c (N - j - 1) := by
    intro N
    induction N with
    | zero =>
      have h1 := h.neg j
      have h2 := h.neg (j + 1)
      rw [range_zero, sum_empty, Nat.cast_zero, zero_sub, h1, show -j - 1 = -(j + 1) by ring, h2]
      ring
    | succ N ih =>
      have h1 := h.step (N - j)
      rw [sum_range_succ, mul_add, ih, show ((N + 1 : ℕ) : ℤ) - j = N - j + 1 by push_cast; ring,
        add_sub_cancel_right]
      linear_combination y ^ (N + 1) * h1
  have h1 := h.period (-j)
  have h2 := h.period (-(j + 1))
  rw [h.neg] at h1 h2
  rw [key, show (n : ℤ) - j = n + -j by ring, h1, show (n : ℤ) + -j - 1 = n + -(j + 1) by ring, h2]
  ring

theorem den_ne (h : Cosines c n σ) (hσ : σ ^ 2 = 1) {y : 𝕜} (h0 : 1 + σ * y ^ n ≠ 0) :
    1 - 2 * y * c 1 + y ^ 2 ≠ 0 := by
  intro hd
  have h1 := h.term y 0
  rw [hd, zero_mul, zero_add, h.zero] at h1
  have h2 : 1 - y * c 1 = 0 := (mul_eq_zero.1 h1.symm).resolve_left h0
  have h3 : y ^ 2 = 1 := by linear_combination hd - 2 * h2
  have h4 : c 1 = y := by linear_combination -y * h2 - c 1 * h3
  have h5 : ∀ d : ℕ, c d = y ^ d ∧ c (d + 1) = y ^ (d + 1) := by
    intro d
    induction d with
    | zero => simp [h.zero, h4]
    | succ d ih =>
      have := h.step (d + 1)
      rw [add_sub_cancel_right, ih.1, ih.2, h4] at this
      push_cast
      exact ⟨ih.2, by linear_combination this + y ^ d * h3⟩
  have h6 := h.period 0
  rw [add_zero, (h5 n).1, h.zero] at h6
  exact h0 (by rw [h6]; linear_combination -hσ)

theorem term_div (h : Cosines c n σ) (hσ : σ ^ 2 = 1) {y : 𝕜} (h0 : 1 + σ * y ^ n ≠ 0) (j : ℤ) :
    (1 + σ * y ^ n) * ((c j - y * c (j + 1)) * (1 - 2 * y * c 1 + y ^ 2)⁻¹) =
      ∑ i ∈ range n, y ^ i * c (i - j) := by
  have h1 := h.den_ne hσ h0
  rw [← mul_assoc, ← h.term y j, mul_comm, inv_mul_cancel_left₀ h1]

end Cosines

/-! ### The identities -/

section
variable [CharZero 𝕜] {I : Interp 𝕜}

theorem sum_single {N j : ℕ} (hj : j < N) (y e : 𝕜) (f : ℤ → 𝕜) (h0 : f 0 = e)
    (h1 : ∀ d : ℤ, d ≠ 0 → |d| < N → f d = 0) :
    ∑ i ∈ range N, y ^ i * f (i - j) = e * y ^ j := by
  rw [sum_eq_single j (fun i hi hij => by
    rw [h1 _ (by omega) (by rw [mem_range] at hi; rw [abs_lt]; omega), mul_zero])
    (fun h => absurd (mem_range.2 hj) h), sub_self, h0, mul_comm]

/-- `n y^j/(1 + y^n)` for `n = 2 M + 1` and `j < n`; `c k` is the family of cosines of
`(2 k + 1) π/n`. -/
theorem odd_fractions (C : CosSums I) (M : ℕ) {j : ℕ} (hj : j < 2 * M + 1) {y : 𝕜}
    (h0 : 1 + y ^ (2 * M + 1) ≠ 0) :
    let c : ℕ → ℤ → 𝕜 := fun k d => I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1))))
    1 + y ≠ 0 ∧ (∀ k, 1 - 2 * y * c k 1 + y ^ 2 ≠ 0) ∧
      (1 + y ^ (2 * M + 1)) * ((-1) ^ j * (1 + y)⁻¹ + 2 * ∑ k ∈ range M,
        (c k j - y * c k (j + 1)) * (1 - 2 * y * c k 1 + y ^ 2)⁻¹) = (2 * M + 1) * y ^ j := by
  intro c
  have hN : (2 * (M : 𝕜) + 1) ≠ 0 := by exact_mod_cast (2 * M).succ_ne_zero
  have hc : ∀ k, Cosines (c k) (2 * M + 1) 1 := fun k => by
    have := C.cosines ((2 * k + 1) * (I.pi / (2 * M + 1))) (2 * M + 1) (2 * k + 1)
      (by push_cast; field_simp)
    rwa [Odd.neg_one_zpow ⟨k, rfl⟩, neg_neg] at this
  have h0' : 1 + 1 * y ^ (2 * M + 1) ≠ 0 := by rwa [one_mul]
  have hodd : Odd (2 * M + 1) := ⟨M, rfl⟩
  have g : (∑ i ∈ range (2 * M + 1), (-y) ^ i) * (1 + y) = 1 + y ^ (2 * M + 1) := by
    have := geom_sum_mul (-y) (2 * M + 1)
    rw [hodd.neg_pow] at this
    linear_combination -this
  have h1 : 1 + y ≠ 0 := right_ne_zero_of_mul (g ▸ h0)
  refine ⟨h1, fun k => (hc k).den_ne (one_pow 2) h0', ?_⟩
  have h2 := fun k => (hc k).term_div (one_pow 2) h0' j
  simp only [one_mul] at h2
  rw [mul_add, mul_left_comm _ (2 : 𝕜), mul_sum, sum_congr rfl fun k _ => h2 k, sum_comm]
  rw [show (1 + y ^ (2 * M + 1)) * ((-1) ^ j * (1 + y)⁻¹) =
    ∑ i ∈ range (2 * M + 1), y ^ i * (-1) ^ ((i : ℤ) - j) by
      rw [← g, mul_comm ((-1 : 𝕜) ^ j), ← mul_assoc, mul_inv_cancel_right₀ h1, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [zpow_sub₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast, zpow_natCast, neg_pow y, div_eq_mul_inv,
        ← inv_pow, inv_neg_one]
      ring]
  rw [mul_sum, ← sum_add_distrib]
  rw [← sum_single hj y (2 * M + 1)
    (fun d => (-1) ^ d + 2 * ∑ k ∈ range M, c k d) (by simp [c, C.zero]; ring) fun d hd h => ?_]
  · refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    ring
  · have := C.odd M d hd (by exact_mod_cast h)
    rw [← eq_neg_iff_add_eq_zero.1 (neg_neg ((-1 : 𝕜) ^ d)).symm, ← this]
    congr 1
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    simp only [c]
    congr 1
    ring

/-- `n y^m/(1 + σ y^n)` for `n = 2 (2 M + 1)` and `m = 2 l < n`.  For `σ = 1` the angles are
`(2 k + 1) π/n` and `ε = -1`; for `σ = -1` they are `2 (k + 1) π/n` and `ε = 1`. -/
theorem even_fractions (M : ℕ) {l : ℕ} (hl : l < 2 * M + 1) {y σ ε : 𝕜} (hε : ε ^ 2 = 1)
    (hσ : σ = -ε) (h0 : 1 + σ * y ^ (2 * (2 * M + 1)) ≠ 0) (c : ℕ → ℤ → 𝕜)
    (hc : ∀ k, Cosines (c k) (2 * (2 * M + 1)) σ)
    (hs : ∀ d : ℤ, d ≠ 0 → |d| < 2 * M + 1 → 2 * ∑ k ∈ range M, c k (2 * d) = -ε ^ d) :
    1 - ε * y ^ 2 ≠ 0 ∧ (∀ k, 1 - 2 * y * c k 1 + y ^ 2 ≠ 0 ∧ 1 + 2 * y * c k 1 + y ^ 2 ≠ 0) ∧
      (1 + σ * y ^ (2 * (2 * M + 1))) * (ε ^ l * (1 - ε * y ^ 2)⁻¹ + ∑ k ∈ range M,
        ((c k (2 * l) - y * c k (2 * l + 1)) * (1 - 2 * y * c k 1 + y ^ 2)⁻¹ +
          (c k (2 * l) + y * c k (2 * l + 1)) * (1 + 2 * y * c k 1 + y ^ 2)⁻¹)) =
        (2 * M + 1) * y ^ (2 * l) := by
  have hσ2 : σ ^ 2 = 1 := by rw [hσ, neg_sq, hε]
  have hεo : ε ^ (2 * M + 1) = ε := by rw [pow_succ, pow_mul, hε, one_pow, one_mul]
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  have hneg : (-y) ^ (2 * (2 * M + 1)) = y ^ (2 * (2 * M + 1)) := (even_two_mul _).neg_pow y
  have h0' : 1 + σ * (-y) ^ (2 * (2 * M + 1)) ≠ 0 := by rwa [hneg]
  have g : (∑ i ∈ range (2 * M + 1), (ε * y ^ 2) ^ i) * (1 - ε * y ^ 2) =
      1 + σ * y ^ (2 * (2 * M + 1)) := by
    have := geom_sum_mul (ε * y ^ 2) (2 * M + 1)
    rw [mul_pow, hεo, ← pow_mul] at this
    rw [hσ]
    linear_combination -this
  have h1 : 1 - ε * y ^ 2 ≠ 0 := right_ne_zero_of_mul (g ▸ h0)
  have hd := fun k => (hc k).den_ne hσ2 h0
  have hd' : ∀ k, 1 + 2 * y * c k 1 + y ^ 2 ≠ 0 := fun k h =>
    (hc k).den_ne hσ2 h0' (by linear_combination h)
  refine ⟨h1, fun k => ⟨hd k, hd' k⟩, ?_⟩
  have h2 : ∀ k, (1 + σ * y ^ (2 * (2 * M + 1))) *
      ((c k (2 * l) - y * c k (2 * l + 1)) * (1 - 2 * y * c k 1 + y ^ 2)⁻¹ +
        (c k (2 * l) + y * c k (2 * l + 1)) * (1 + 2 * y * c k 1 + y ^ 2)⁻¹) =
      ∑ i ∈ range (2 * M + 1), (y ^ 2) ^ i * (2 * c k (2 * ((i : ℤ) - l))) := fun k => by
    have e1 := (hc k).term_div hσ2 h0 (2 * l)
    have e2 := (hc k).term_div hσ2 h0' (2 * l)
    rw [hneg, show 1 - 2 * -y * c k 1 + (-y) ^ 2 = 1 + 2 * y * c k 1 + y ^ 2 by ring,
      show c k (2 * l) - -y * c k (2 * l + 1) = c k (2 * l) + y * c k (2 * l + 1) by ring] at e2
    rw [mul_add, e1, e2, ← sum_add_distrib]
    have hs2 : ∀ (f : ℕ → 𝕜) (N : ℕ), ∑ i ∈ range (2 * N), f i =
        ∑ i ∈ range N, (f (2 * i) + f (2 * i + 1)) := fun f N => by
      induction N with
      | zero => simp
      | succ N ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring
    rw [hs2]
    refine sum_congr rfl fun i _ => ?_
    rw [(even_two_mul i).neg_pow, (odd_two_mul_add_one i).neg_pow, pow_mul,
      show ((2 * i : ℕ) : ℤ) - 2 * l = 2 * (i - l) by push_cast; ring]
    ring
  rw [mul_add, mul_sum, sum_congr rfl fun k _ => h2 k, sum_comm]
  rw [show (1 + σ * y ^ (2 * (2 * M + 1))) * (ε ^ l * (1 - ε * y ^ 2)⁻¹) =
    ∑ i ∈ range (2 * M + 1), (y ^ 2) ^ i * ε ^ ((i : ℤ) - l) by
      rw [← g, mul_comm (ε ^ l), ← mul_assoc, mul_inv_cancel_right₀ h1, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      have e : (ε ^ l)⁻¹ = ε ^ l := inv_eq_of_mul_eq_one_left (by
        rw [← mul_pow, ← pow_two, hε, one_pow])
      rw [zpow_sub₀ hε0, zpow_natCast, zpow_natCast, div_eq_mul_inv, e, mul_pow]
      ring]
  rw [← sum_add_distrib, pow_mul]
  rw [← sum_single hl (y ^ 2) (2 * M + 1) (fun d => ε ^ d + 2 * ∑ k ∈ range M, c k (2 * d))
    (by simp [(hc _).zero]; ring) fun d hd h => by rw [hs d hd (by exact_mod_cast h)]; ring]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_add, mul_sum]

end

end OSR.Toolkit
