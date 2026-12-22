module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import OSR.Toolkit.EntireHypergeometric

@[expose] public section

/-!
# Derivatives of the Bessel function `J`

Mathlib's `Complex.besselJ a x` is `(x/2)^a ₀F₁(a + 1; -(x/2)²) / Γ(a + 1)`.  This file has
`2 J_a' = J_(a-1) - J_(a+1)` off the cut, and `J₀' = -J₁`, `2 J_(n+1)' = J_n - J_(n+2)` everywhere
for a natural number `n` (DLMF 10.6.1, 10.6.3), and the real-valued function.
-/

namespace OSR.Toolkit

open Complex Filter Topology

theorem hasDerivAt_neg_half_sq (x : ℂ) : HasDerivAt (fun y : ℂ => -(y / 2) ^ 2) (-(x / 2)) x := by
  refine ((((hasDerivAt_id' x).div_const 2).fun_pow 2).fun_neg).congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_zeroF1_half (c x : ℂ) :
    HasDerivAt (fun y : ℂ => regularizedHGFun 0 {c} (-(y / 2) ^ 2))
      (regularizedHGFun 0 {c + 1} (-(x / 2) ^ 2) * -(x / 2)) x :=
  (hasDerivAt_regularizedHGFun_zero c _).comp x (hasDerivAt_neg_half_sq x)

/-- `2 J_a' = J_(a-1) - J_(a+1)` off the cut. -/
theorem hasDerivAt_besselJ {a x : ℂ} (hx : x ∈ slitPlane) :
    HasDerivAt (besselJ a) ((besselJ (a - 1) x - besselJ (a + 1) x) / 2) x := by
  have hx0 : x / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hx) two_ne_zero
  have hs : x / 2 ∈ slitPlane := by
    rcases hx with h | h
    · exact .inl (by simpa using h)
    · exact .inr (by simpa using h)
  have h := (((hasDerivAt_id' x).div_const 2).cpow_const (c := a) hs).mul
    (hasDerivAt_zeroF1_half (a + 1) x)
  refine h.congr_deriv ?_
  have e0 : ∀ b : ℂ, (x / 2) ^ (b + 1) = (x / 2) ^ b * (x / 2) := fun b => by
    rw [cpow_add _ _ hx0, cpow_one]
  have e1 : (x / 2) ^ a = (x / 2) ^ (a - 1) * (x / 2) := by rw [← e0, sub_add_cancel]
  have e2 : (x / 2) ^ (a + 1) = (x / 2) ^ (a - 1) * (x / 2) ^ 2 := by rw [e0, e1]; ring
  have e3 := regularizedHGFun_zero_singleton_eq_mul_add_mul a (-(x / 2) ^ 2)
  rw [besselJ, besselJ, e1, e2, sub_add_cancel, e3, show a + 1 + 1 = a + 2 by ring]
  ring

theorem besselJ_natCast (n : ℕ) (x : ℂ) :
    besselJ n x = (x / 2) ^ n * regularizedHGFun 0 {(n : ℂ) + 1} (-(x / 2) ^ 2) := by
  rw [besselJ, cpow_natCast]

/-- `J₀' = -J₁`. -/
theorem hasDerivAt_besselJ_zero (x : ℂ) : HasDerivAt (besselJ 0) (-besselJ 1 x) x := by
  have h0 : besselJ 0 = fun y => regularizedHGFun 0 {(1 : ℂ)} (-(y / 2) ^ 2) := by
    funext y; simp [besselJ]
  rw [h0]
  refine (hasDerivAt_zeroF1_half 1 x).congr_deriv ?_
  rw [besselJ, cpow_one]
  ring

/-- `2 J_(n+1)' = J_n - J_(n+2)`. -/
theorem hasDerivAt_besselJ_succ (n : ℕ) (x : ℂ) :
    HasDerivAt (besselJ (n + 1)) ((besselJ n x - besselJ (n + 2) x) / 2) x := by
  have h0 : besselJ ((n : ℂ) + 1) =
      fun y => (y / 2) ^ (n + 1) * regularizedHGFun 0 {(n : ℂ) + 2} (-(y / 2) ^ 2) := by
    funext y
    have := besselJ_natCast (n + 1) y
    push_cast at this
    rw [this, add_assoc, one_add_one_eq_two]
  have h2 := besselJ_natCast (n + 2) x
  push_cast at h2
  have e3 := regularizedHGFun_zero_singleton_eq_mul_add_mul ((n : ℂ) + 1) (-(x / 2) ^ 2)
  rw [h0, h2, besselJ_natCast, e3]
  refine ((((hasDerivAt_id' x).div_const 2).fun_pow (n + 1)).fun_mul
    (hasDerivAt_zeroF1_half ((n : ℂ) + 2) x)).congr_deriv ?_
  rw [Nat.add_sub_cancel, show (n : ℂ) + 1 + 1 = n + 2 by ring, show (n : ℂ) + 1 + 2 = n + 2 + 1 by ring]
  push_cast
  ring

/-! ### Over ℝ -/

/-- `J_a(x)` over ℝ. -/
noncomputable def realBesselJ (a x : ℝ) : ℝ := (besselJ a x).re

theorem regularizedHGFun_zero_ofReal (c w : ℝ) :
    (regularizedHGFun 0 {(c : ℂ)} w).im = 0 := by
  have h : ∀ n : ℕ, regularizedHGFunCoeff 0 {(c : ℂ)} n * (w : ℂ) ^ n =
      ((1 / (n.factorial * Real.Gamma (c + n)) * w ^ n : ℝ) : ℂ) := fun n => by
    simp [regularizedHGFunCoeff, ← Complex.Gamma_ofReal]
  rw [← (hasSum_regularizedHGFun (by simp) _).tsum_eq, tsum_congr h, ← ofReal_tsum, ofReal_im]

/-- The complex function extends the real one. -/
theorem besselJ_ofReal {a x : ℝ} (h : 0 < x ∨ ∃ n : ℤ, a = n) :
    besselJ a x = realBesselJ a x := by
  refine Complex.ext rfl ?_
  have h1 := regularizedHGFun_zero_ofReal (a + 1) (-(x / 2) ^ 2)
  have h2 : ((x : ℂ) / 2) ^ (a : ℂ) = (((x / 2) ^ a : ℝ) : ℂ) := by
    rcases h with h | ⟨n, rfl⟩
    · rw [ofReal_cpow (by positivity)]; push_cast; rfl
    · rw [ofReal_intCast, cpow_intCast, Real.rpow_intCast]; push_cast; rfl
  push_cast at h1
  rw [besselJ, h2, im_ofReal_mul, h1, mul_zero, ofReal_im]

theorem hasDerivAt_realBesselJ {a x : ℝ} (hx : 0 < x) :
    HasDerivAt (realBesselJ a) ((realBesselJ (a - 1) x - realBesselJ (a + 1) x) / 2) x := by
  refine (hasDerivAt_besselJ (a := a) (x := x) (.inl (by simpa using hx))).real_of_complex.congr_deriv ?_
  rw [div_ofNat_re, sub_re, realBesselJ, realBesselJ]
  push_cast
  rfl

theorem hasDerivAt_realBesselJ_zero (x : ℝ) : HasDerivAt (realBesselJ 0) (-realBesselJ 1 x) x := by
  have h := (hasDerivAt_besselJ_zero x).real_of_complex
  have e : realBesselJ 0 = fun x : ℝ => (besselJ 0 x).re := by funext x; simp [realBesselJ]
  rw [e]
  simpa [realBesselJ] using h

theorem hasDerivAt_realBesselJ_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (realBesselJ (n + 1)) ((realBesselJ n x - realBesselJ (n + 2) x) / 2) x := by
  have h := (hasDerivAt_besselJ_succ n x).real_of_complex
  have e : realBesselJ (n + 1) = fun x : ℝ => (besselJ (n + 1) x).re := by
    funext x; simp [realBesselJ]
  rw [e]
  simpa [realBesselJ, div_ofNat_re] using h

end OSR.Toolkit
