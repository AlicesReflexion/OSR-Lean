module

public import OSR.HeadSemantics
public import OSR.Toolkit.IncompleteGamma

@[expose] public section

/-!
# `ExpIntegralE`

`ExpIntegralE[n, z] = z^(n-1) Γ(1-n, z)` (DLMF 8.19.1), with the incomplete gamma function of
`OSR.Toolkit.IncompleteGamma`; for `Re z > 0` it is `∫_1^∞ t^(-n) e^(-z t) dt`.

Over ℂ it is defined for `z` off the cut `(-∞, 0]`, and for every `z ≠ 0` if `n` is `0` or a negative
integer, where it is `e⁻ᶻ` times a polynomial in `1/z`.  Over ℝ it is defined for `x > 0`, and for
every `x ≠ 0` if `n` is `0` or a negative integer; for the other `n` and `x < 0` Mathematica's value
is not real.  The value at `z = 0`, which is `1/(n-1)` for `Re n > 1`, is left out.
`complexExpIntegralE_ofReal` says that the complex function extends the real one.

Convention: Mathematica's `ExpIntegralE` (reference.wolfram.com/language/ref/ExpIntegralE.html).
Checked numerically with Wolfram Engine 15.0: `ExpIntegralE[n, z]` minus the formula is below
`1e-9` at `(n, z) = (0.5, 2), (1, 0.4), (2, 1.5), (-2, -0.7), (1.2+i, -1+0.5i), (0, -2), (3, -1-i),
(-1, -1+0.3i), (-0.6, -2+0.4i)`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- `z^(n-1) Γ(1-n, z)` over ℂ. -/
noncomputable def complexExpIntegralE (n z : ℂ) : ℂ :=
  z ^ (n - 1) * complexIncompleteGamma (1 - n) z

/-- `x^(n-1) Γ(1-n, x)` over ℝ. -/
noncomputable def realExpIntegralE (n x : ℝ) : ℝ := x ^ (n - 1) * realIncompleteGamma (1 - n) x

/-- Where `ExpIntegralE[n, z]` is defined over ℂ. -/
def ExpIntegralEDomain (n : ℂ) : Set ℂ :=
  {z | z ∈ Complex.slitPlane ∨ z ≠ 0 ∧ ∃ k : ℕ, n = -k}

/-- Where `ExpIntegralE[n, x]` is defined over ℝ. -/
def RealExpIntegralEDomain (n : ℝ) : Set ℝ := {x | 0 < x ∨ x ≠ 0 ∧ ∃ k : ℕ, n = -k}

theorem expIntegralEDomain_ne_zero {n z : ℂ} (h : z ∈ ExpIntegralEDomain n) : z ≠ 0 :=
  h.elim Complex.slitPlane_ne_zero And.left

theorem realExpIntegralEDomain_ne_zero {n x : ℝ} (h : x ∈ RealExpIntegralEDomain n) : x ≠ 0 :=
  h.elim ne_of_gt And.left

theorem expIntegralEDomain_gamma {n z : ℂ} (h : z ∈ ExpIntegralEDomain n) :
    z ∈ GammaDomain (1 - n) :=
  h.imp id fun ⟨_, k, hk⟩ => ⟨k, by rw [hk]; ring⟩

theorem expIntegralEDomain_sub_one {n z : ℂ} (h : z ∈ ExpIntegralEDomain n) :
    z ∈ ExpIntegralEDomain (n - 1) :=
  h.imp id fun ⟨h0, k, hk⟩ => ⟨h0, k + 1, by rw [hk]; push_cast; ring⟩

theorem realExpIntegralEDomain_sub_one {n x : ℝ} (h : x ∈ RealExpIntegralEDomain n) :
    x ∈ RealExpIntegralEDomain (n - 1) :=
  h.imp id fun ⟨h0, k, hk⟩ => ⟨h0, k + 1, by rw [hk]; push_cast; ring⟩

/-- A power `z^c` off `(-∞, 0]`, or with an integer exponent. -/
theorem hasDerivAt_cpow_of_int {c z : ℂ}
    (h : z ∈ Complex.slitPlane ∨ z ≠ 0 ∧ ∃ k : ℤ, c = k) :
    HasDerivAt (fun v : ℂ => v ^ c) (c * z ^ (c - 1)) z := by
  rcases h with h | ⟨h0, k, rfl⟩
  · simpa using (hasDerivAt_id z).cpow_const (c := c) h
  · have h1 := hasDerivAt_zpow k z (Or.inl h0)
    have h2 : z ^ ((k : ℂ) - 1) = z ^ (k - 1) := by
      rw [← Complex.cpow_intCast]; push_cast; rfl
    rw [h2]
    exact h1.congr_of_eventuallyEq (.of_forall fun v => Complex.cpow_intCast v k)

/-- `E_n' = -E_(n-1)`. -/
theorem hasDerivAt_complexExpIntegralE {n z : ℂ} (h : z ∈ ExpIntegralEDomain n) :
    HasDerivAt (complexExpIntegralE n) (-complexExpIntegralE (n - 1) z) z := by
  have h0 := expIntegralEDomain_ne_zero h
  have hg := expIntegralEDomain_gamma h
  have h1 := hasDerivAt_cpow_of_int (c := n - 1) (z := z)
    (h.imp id fun ⟨h0, k, hk⟩ => ⟨h0, -(k + 1), by rw [hk]; push_cast; ring⟩)
  refine (h1.fun_mul (hasDerivAt_complexIncompleteGamma hg)).congr_deriv ?_
  have e1 : (1 : ℂ) - (n - 1) = 1 - n + 1 := by ring
  have e2 : z ^ (n - 1) = z ^ (n - 1 - 1) * z := by
    conv_lhs => rw [← sub_add_cancel (n - 1) 1, Complex.cpow_add _ _ h0, Complex.cpow_one]
  have e3 : z ^ (n - 1 - 1) * z ^ (1 - n) = z⁻¹ := by
    rw [← Complex.cpow_add _ _ h0, show n - 1 - 1 + (1 - n) = -1 by ring, Complex.cpow_neg_one]
  have e4 : z ^ (1 - n) = z ^ (1 - n - 1) * z := by
    conv_lhs => rw [← sub_add_cancel (1 - n) 1, Complex.cpow_add _ _ h0, Complex.cpow_one]
  rw [complexExpIntegralE, e1, complexIncompleteGamma_add_one hg, e2]
  rw [e4]
  ring

/-- The complex function extends the real one. -/
theorem complexExpIntegralE_ofReal {n x : ℝ} (h : x ∈ RealExpIntegralEDomain n) :
    complexExpIntegralE n x = realExpIntegralE n x := by
  have hg : x ∈ RealGammaDomain (1 - n) := h.imp id fun ⟨_, k, hk⟩ => ⟨k, by rw [hk]; ring⟩
  have hp : ((x ^ (n - 1) : ℝ) : ℂ) = (x : ℂ) ^ ((n : ℂ) - 1) := by
    rcases h with h | ⟨h0, k, rfl⟩
    · rw [Complex.ofReal_cpow h.le]; push_cast; rfl
    · rw [show (-(k : ℝ) - 1) = ((-(k + 1) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
        show (((-(k : ℝ) : ℝ) : ℂ) - 1) = ((-(k + 1) : ℤ) : ℂ) by push_cast; ring,
        Complex.cpow_intCast, Complex.ofReal_zpow]
  rw [complexExpIntegralE, realExpIntegralE, Complex.ofReal_mul, hp,
    ← complexIncompleteGamma_ofReal hg]
  push_cast
  rfl

theorem isOpen_realExpIntegralEDomain (n : ℝ) : IsOpen (RealExpIntegralEDomain n) := by
  by_cases h : ∃ k : ℕ, n = -k
  · simp only [RealExpIntegralEDomain, h, and_true]
    exact isOpen_Ioi.union isOpen_ne
  · simp only [RealExpIntegralEDomain, h, and_false, or_false]
    exact isOpen_Ioi

/-- `E_n' = -E_(n-1)` over ℝ. -/
theorem hasDerivAt_realExpIntegralE {n x : ℝ} (h : x ∈ RealExpIntegralEDomain n) :
    HasDerivAt (realExpIntegralE n) (-realExpIntegralE (n - 1) x) x := by
  have hc : (x : ℂ) ∈ ExpIntegralEDomain n :=
    h.imp (fun h => Or.inl (by simpa using h))
      fun ⟨h0, k, hk⟩ => ⟨by exact_mod_cast h0, k, by rw [hk]; push_cast; rfl⟩
  have h1 := (hasDerivAt_complexExpIntegralE hc).real_of_complex
  have h2 := complexExpIntegralE_ofReal (realExpIntegralEDomain_sub_one h)
  push_cast at h2
  rw [h2, ← Complex.ofReal_neg, Complex.ofReal_re] at h1
  refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem
    ((isOpen_realExpIntegralEDomain n).mem_nhds h) fun y hy => ?_)
  change _ = (complexExpIntegralE n y).re
  rw [complexExpIntegralE_ofReal hy, Complex.ofReal_re]

/-- RUBI's `ExpIntegralE[n, z]`. -/
noncomputable def expIntegralE : HeadSem where
  sym := ⟨"rubi1", "ExpIntegralE"⟩
  real := some (.point (fun xs => match xs with | [n, x] => realExpIntegralE n x | _ => 0)
    (fun xs => match xs with | [n, x] => x ∈ RealExpIntegralEDomain n | _ => False))
  complex := some (.point (fun xs => match xs with | [n, z] => complexExpIntegralE n z | _ => 0)
    (fun xs => match xs with | [n, z] => z ∈ ExpIntegralEDomain n | _ => False))

end OSR.Heads
