module

public import OSR.Toolkit.BinomialFractionSums
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-! # Partial fractions of `1 / (1 - y^N)` over the roots of unity -/

namespace OSR.Toolkit

open Finset

/-- `∑ 1 / (1 - y / ζ^k) = N / (1 - y^N)`, over `k = 1, …, N`, for a primitive root of unity `ζ`. -/
theorem sum_root_fractions {F : Type} [Field F] {N : ℕ} (hN : N ≠ 0) {ζ y : F} (hz : IsPrimitiveRoot ζ N)
    (hy : y ^ N ≠ 1) :
    (∀ k : ℕ, 1 - y * (ζ ^ k)⁻¹ ≠ 0) ∧
      ∑ k ∈ range N, (1 - y * (ζ ^ (k + 1))⁻¹)⁻¹ = N * (1 - y ^ N)⁻¹ := by
  have hp : ∀ k : ℕ, (y * (ζ ^ k)⁻¹) ^ N = y ^ N := fun k => by
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm k N, pow_mul, hz.pow_eq_one, one_pow, inv_one, mul_one]
  have h0 : ∀ k : ℕ, 1 - y * (ζ ^ k)⁻¹ ≠ 0 := fun k h => hy (by
    rw [← hp k, ← sub_eq_zero.1 h, one_pow])
  have hd : 1 - y ^ N ≠ 0 := sub_ne_zero.2 hy.symm
  refine ⟨h0, ?_⟩
  have hk : ∀ k ∈ range N, (1 - y * (ζ ^ (k + 1))⁻¹)⁻¹ =
      (1 - y ^ N)⁻¹ * ∑ j ∈ range N, y ^ j * ((ζ⁻¹ ^ j) * (ζ⁻¹ ^ j) ^ k) := fun k _ => by
    have g := mul_neg_geom_sum (y * (ζ ^ (k + 1))⁻¹) N
    rw [hp] at g
    have e : ∑ j ∈ range N, y ^ j * ((ζ⁻¹ ^ j) * (ζ⁻¹ ^ j) ^ k) =
        ∑ j ∈ range N, (y * (ζ ^ (k + 1))⁻¹) ^ j := sum_congr rfl fun j _ => by
      rw [mul_pow, ← inv_pow, ← pow_mul, ← pow_mul, ← pow_add]
      ring_nf
    rw [e, ← g]
    have := h0 (k + 1)
    have h4 : ∑ i ∈ range N, (y * (ζ ^ (k + 1))⁻¹) ^ i ≠ 0 := right_ne_zero_of_mul (g ▸ hd)
    generalize ∑ i ∈ range N, (y * (ζ ^ (k + 1))⁻¹) ^ i = T at *
    generalize 1 - y * (ζ ^ (k + 1))⁻¹ = D at *
    field_simp
  rw [sum_congr rfl hk, ← mul_sum, sum_comm, mul_comm]
  congr 1
  rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.pos_of_ne_zero hN))]
  · simp
  · intro j hj j0
    rw [← mul_sum, ← mul_sum]
    have h1 : ζ⁻¹ ^ j ≠ 1 := hz.inv.pow_ne_one_of_pos_of_lt j0 (mem_range.1 hj)
    have h2 : ∑ k ∈ range N, (ζ⁻¹ ^ j) ^ k = 0 := by
      rw [geom_sum_eq h1, ← pow_mul, mul_comm j N, pow_mul, hz.inv.pow_eq_one, one_pow, sub_self, zero_div]
    rw [h2, mul_zero, mul_zero]

/-- `ζ^k`, as RUBI writes it. -/
theorem exp_root {N : ℕ} (k : ℕ) {e : ℂ} (he : e = 2 * (k : ℂ) / N) :
    Complex.exp (Complex.I * Real.pi * e) = Complex.exp (2 * Real.pi * Complex.I / N) ^ k := by
  rw [← Complex.exp_nat_mul, he]
  ring_nf

end OSR.Toolkit
