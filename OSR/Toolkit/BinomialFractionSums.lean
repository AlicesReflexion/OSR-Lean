module

public import OSR.Toolkit.BinomialPartialFractions
public import OSR.Toolkit.LinearCombinationSums

@[expose] public section

/-! # Partial fractions of `x^j / (a + b x^n)` with constants `r` and `s`

The identities of `BinomialPartialFractions` for `y = s x / r` with `b r^n = ±a s^n`, and a finite
sum from `1` as the statements read it. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.Heads Finset

/-- **A sum from `1` to a natural number**; the summand has a value at all natural numbers. -/
theorem finiteSum_one {α : Type} [Field α] [CharZero α] {E : Ext α}
    (hS : E.Gives finiteSum.sym finiteSumMeaning) {g : PFun α} {b : α} (M : ℕ) (hb : b = M)
    {c : ℕ → α} (hg : ∀ k : ℕ, g.dom ((k : α) + 1) ∧ g.val ((k : α) + 1) = c k) :
    ((∃ v, g.dom v) ∧ E.bindDefined finiteSum.sym [g] [1, b]) ∧
      E.bind finiteSum.sym [g.val] [1, b] = ∑ k ∈ range M, c k := by
  subst hb
  have h0 : sumRange (1 : α) (M : α) = Finset.Icc 1 (M : ℤ) := by
    have := sumRange_cast (α := α) 1 M
    simpa using this
  have h1 : ∀ k ∈ Finset.Icc (1 : ℤ) M, (((k - 1).toNat : ℕ) : α) + 1 = (k : α) := fun k hk => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by have := (Finset.mem_Icc.1 hk).1; omega)]
    push_cast
    ring
  refine ⟨⟨⟨_, (hg 0).1⟩, (hS.2 _ _).2 ⟨⟨1, Int.cast_one⟩, ⟨M, by simp⟩, fun k hk => ?_⟩⟩, ?_⟩
  · rw [h0] at hk
    exact h1 k hk ▸ (hg (k - 1).toNat).1
  · rw [hS.1]
    change ∑ k ∈ sumRange (1 : α) (M : α), g.val (k : α) = _
    rw [h0]
    refine (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ) + 1) ?_ ?_ ?_ ?_).symm
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro b hb; rw [Finset.mem_Icc] at hb
      exact ⟨(b - 1).toNat, by rw [Finset.mem_range]; omega, by omega⟩
    · intro k _; rw [← (hg k).2]; push_cast; rfl

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {a b r s x : 𝕜}

theorem den_scale (hr : r ≠ 0) (c : 𝕜) : r ^ 2 - 2 * r * s * c * x + s ^ 2 * x ^ 2 =
    r ^ 2 * (1 - 2 * (s * x / r) * c + (s * x / r) ^ 2) := by
  field_simp

/-- `n = 2 M + 1` and `b r^n = a s^n`, with the angles `(2 k + 1) π / n`. -/
theorem odd_binomial (C : CosSums I) (M : ℕ) {j : ℕ} (hj : j < 2 * M + 1) (hr : r ≠ 0)
    (h : b * r ^ (2 * M + 1) = a * s ^ (2 * M + 1)) (h0 : a + b * x ^ (2 * M + 1) ≠ 0) :
    let c : ℕ → ℤ → 𝕜 := fun k d => I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1))))
    a ≠ 0 ∧ r + s * x ≠ 0 ∧ (∀ k, r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0) ∧
      r ^ j * (a + b * x ^ (2 * M + 1)) * ((-1) ^ j * r * (r + s * x)⁻¹ +
        2 * r * ∑ k ∈ range M, (r * c k j - s * c k (j + 1) * x) *
          (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹) = a * (2 * M + 1) * (s * x) ^ j := by
  intro c
  have e : a + b * x ^ (2 * M + 1) = a * (1 + (s * x / r) ^ (2 * M + 1)) := by
    have hr' := pow_ne_zero (2 * M + 1) hr
    rw [div_pow, mul_pow]
    field_simp
    linear_combination x ^ (2 * M + 1) * h
  rw [e] at h0 ⊢
  obtain ⟨h1, h2, h3⟩ := odd_fractions C M hj (right_ne_zero_of_mul h0)
  have hc : c = (fun k d => I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) : ℕ → ℤ → 𝕜) := rfl
  rw [← hc] at h2 h3
  clear_value c
  have e1 : r + s * x = r * (1 + s * x / r) := by field_simp
  refine ⟨left_ne_zero_of_mul h0, e1 ▸ mul_ne_zero hr h1,
    fun k => by rw [den_scale hr]; exact mul_ne_zero (pow_ne_zero 2 hr) (h2 k), ?_⟩
  have e2 : ∀ k, (r * c k j - s * c k (j + 1) * x) *
      (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ = r⁻¹ * ((c k j - s * x / r * c k (j + 1)) *
        (1 - 2 * (s * x / r) * c k 1 + (s * x / r) ^ 2)⁻¹) := fun k => by
    rw [den_scale hr, mul_inv, show r * c k j - s * c k (j + 1) * x =
      r * (c k j - s * x / r * c k (j + 1)) by field_simp]
    generalize (1 - 2 * (s * x / r) * c k 1 + (s * x / r) ^ 2)⁻¹ = D
    field_simp
  rw [sum_congr rfl fun k _ => e2 k, ← mul_sum, e1, mul_inv]
  have e3 : (s * x) ^ j = r ^ j * (s * x / r) ^ j := by rw [← mul_pow]; congr 1; field_simp
  rw [e3]
  refine Eq.trans ?_ ((congrArg (fun z => a * r ^ j * z) h3).trans (by ring))
  generalize (1 + s * x / r)⁻¹ = D1
  field_simp

/-- `n = 2 (2 M + 1)` and `b r^n = σ a s^n`; for `σ = 1` the angles are `(2 k + 1) π / n` and
`ε = -1`, for `σ = -1` they are `2 (k + 1) π / n` and `ε = 1`. -/
theorem even_binomial (M : ℕ) {l : ℕ} (hl : l < 2 * M + 1) {σ ε : 𝕜} (hε : ε ^ 2 = 1)
    (hσ : σ = -ε) (hr : r ≠ 0) (h : b * r ^ (2 * (2 * M + 1)) = σ * a * s ^ (2 * (2 * M + 1)))
    (h0 : a + b * x ^ (2 * (2 * M + 1)) ≠ 0) (c : ℕ → ℤ → 𝕜)
    (hc : ∀ k, Cosines (c k) (2 * (2 * M + 1)) σ)
    (hs : ∀ d : ℤ, d ≠ 0 → |d| < 2 * M + 1 → 2 * ∑ k ∈ range M, c k (2 * d) = -ε ^ d) :
    a ≠ 0 ∧ r ^ 2 - ε * s ^ 2 * x ^ 2 ≠ 0 ∧
      (∀ k, r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0 ∧
        r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0) ∧
      r ^ (2 * l) * (a + b * x ^ (2 * (2 * M + 1))) *
        (ε ^ l * r ^ 2 * (r ^ 2 - ε * s ^ 2 * x ^ 2)⁻¹ + r * ∑ k ∈ range M,
          ((r * c k (2 * l) - s * c k (2 * l + 1) * x) *
              (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ +
            (r * c k (2 * l) + s * c k (2 * l + 1) * x) *
              (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)) =
        a * (2 * M + 1) * (s * x) ^ (2 * l) := by
  have e : a + b * x ^ (2 * (2 * M + 1)) = a * (1 + σ * (s * x / r) ^ (2 * (2 * M + 1))) := by
    have hr' := pow_ne_zero (2 * (2 * M + 1)) hr
    rw [div_pow, mul_pow]
    field_simp
    linear_combination x ^ (2 * (2 * M + 1)) * h
  rw [e] at h0 ⊢
  obtain ⟨h1, h2, h3⟩ := even_fractions M hl hε hσ (right_ne_zero_of_mul h0) c hc hs
  have e1 : r ^ 2 - ε * s ^ 2 * x ^ 2 = r ^ 2 * (1 - ε * (s * x / r) ^ 2) := by field_simp
  have p1 : ∀ k, r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 =
      r ^ 2 * (1 + 2 * (s * x / r) * c k 1 + (s * x / r) ^ 2) := fun k => by field_simp
  refine ⟨left_ne_zero_of_mul h0, e1 ▸ mul_ne_zero (pow_ne_zero 2 hr) h1, fun k =>
    ⟨by rw [den_scale hr]; exact mul_ne_zero (pow_ne_zero 2 hr) (h2 k).1,
      by rw [p1]; exact mul_ne_zero (pow_ne_zero 2 hr) (h2 k).2⟩, ?_⟩
  have e2 : ∀ k, (r * c k (2 * l) - s * c k (2 * l + 1) * x) *
        (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ +
      (r * c k (2 * l) + s * c k (2 * l + 1) * x) *
        (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ =
      r⁻¹ * ((c k (2 * l) - s * x / r * c k (2 * l + 1)) *
          (1 - 2 * (s * x / r) * c k 1 + (s * x / r) ^ 2)⁻¹ +
        (c k (2 * l) + s * x / r * c k (2 * l + 1)) *
          (1 + 2 * (s * x / r) * c k 1 + (s * x / r) ^ 2)⁻¹) := fun k => by
    rw [den_scale hr, p1, mul_inv, mul_inv]
    generalize (1 - 2 * (s * x / r) * c k 1 + (s * x / r) ^ 2)⁻¹ = D1
    generalize (1 + 2 * (s * x / r) * c k 1 + (s * x / r) ^ 2)⁻¹ = D2
    field_simp
  rw [sum_congr rfl fun k _ => e2 k, ← mul_sum, e1, mul_inv]
  have e3 : (s * x) ^ (2 * l) = r ^ (2 * l) * (s * x / r) ^ (2 * l) := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e3]
  refine Eq.trans ?_ ((congrArg (fun z => a * r ^ (2 * l) * z) h3).trans (by ring))
  generalize (1 - ε * (s * x / r) ^ 2)⁻¹ = D1
  field_simp

/-- `even_binomial` with `b r^n = a s^n`. -/
theorem even_binomial_pos (C : CosSums I) (M : ℕ) {l : ℕ} (hl : l < 2 * M + 1) (hr : r ≠ 0)
    (h : b * r ^ (2 * (2 * M + 1)) = a * s ^ (2 * (2 * M + 1)))
    (h0 : a + b * x ^ (2 * (2 * M + 1)) ≠ 0) :
    let c : ℕ → ℤ → 𝕜 := fun k d => I.cos (d * ((2 * k + 1) * (I.pi / (2 * (2 * M + 1)))))
    a ≠ 0 ∧ r ^ 2 + s ^ 2 * x ^ 2 ≠ 0 ∧
      (∀ k, r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0 ∧
        r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0) ∧
      r ^ (2 * l) * (a + b * x ^ (2 * (2 * M + 1))) *
        ((-1) ^ l * r ^ 2 * (r ^ 2 + s ^ 2 * x ^ 2)⁻¹ + r * ∑ k ∈ range M,
          ((r * c k (2 * l) - s * c k (2 * l + 1) * x) *
              (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ +
            (r * c k (2 * l) + s * c k (2 * l + 1) * x) *
              (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)) =
        a * (2 * M + 1) * (s * x) ^ (2 * l) := by
  intro c
  have hN : (2 * (M : 𝕜) + 1) ≠ 0 := by exact_mod_cast (2 * M).succ_ne_zero
  have := even_binomial (b := b) (x := x) (s := s) (a := a) M hl (σ := 1) (ε := -1) (by norm_num)
    (by norm_num) hr (by rw [one_mul]; exact h) h0 c (fun k => by
      have := C.cosines ((2 * k + 1) * (I.pi / (2 * (2 * M + 1)))) (2 * (2 * M + 1)) (2 * k + 1)
        (by push_cast; field_simp)
      rwa [Odd.neg_one_zpow ⟨k, rfl⟩, neg_neg] at this)
    (fun d hd h => by
      rw [← C.odd M d hd h]
      refine congrArg _ (sum_congr rfl fun k _ => congrArg I.cos ?_)
      push_cast
      field_simp)
  simpa only [neg_mul, one_mul, sub_neg_eq_add] using this

/-- `even_binomial` with `b r^n = -a s^n`. -/
theorem even_binomial_neg (C : CosSums I) (M : ℕ) {l : ℕ} (hl : l < 2 * M + 1) (hr : r ≠ 0)
    (h : b * r ^ (2 * (2 * M + 1)) = -a * s ^ (2 * (2 * M + 1)))
    (h0 : a + b * x ^ (2 * (2 * M + 1)) ≠ 0) :
    let c : ℕ → ℤ → 𝕜 := fun k d => I.cos (d * ((2 * (k + 1)) * (I.pi / (2 * (2 * M + 1)))))
    a ≠ 0 ∧ r ^ 2 - s ^ 2 * x ^ 2 ≠ 0 ∧
      (∀ k, r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0 ∧
        r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2 ≠ 0) ∧
      r ^ (2 * l) * (a + b * x ^ (2 * (2 * M + 1))) *
        (r ^ 2 * (r ^ 2 - s ^ 2 * x ^ 2)⁻¹ + r * ∑ k ∈ range M,
          ((r * c k (2 * l) - s * c k (2 * l + 1) * x) *
              (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ +
            (r * c k (2 * l) + s * c k (2 * l + 1) * x) *
              (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)) =
        a * (2 * M + 1) * (s * x) ^ (2 * l) := by
  intro c
  have hN : (2 * (M : 𝕜) + 1) ≠ 0 := by exact_mod_cast (2 * M).succ_ne_zero
  have := even_binomial (b := b) (x := x) (s := s) (a := a) M hl (σ := -1) (ε := 1) (one_pow 2)
    rfl hr (by rw [neg_one_mul]; exact h) h0 c (fun k => by
      have := C.cosines ((2 * (k + 1)) * (I.pi / (2 * (2 * M + 1)))) (2 * (2 * M + 1)) (2 * (k + 1))
        (by push_cast; field_simp)
      rwa [Even.neg_one_zpow ⟨k + 1, by ring⟩] at this)
    (fun d hd h => by
      rw [one_zpow, ← C.even M d hd h]
      refine congrArg _ (sum_congr rfl fun k _ => congrArg I.cos ?_)
      push_cast
      field_simp)
  simpa only [one_pow, one_mul] using this

end OSR.Toolkit
