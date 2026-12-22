module

public import OSR.FractionalPower.InverseFunctions

@[expose] public section

/-!
# `arccosh` over the complex numbers

`FnC.arccosh z = log (z + √(z - 1) √(z + 1))` is the principal value (Mathematica's `ArcCosh`),
defined in the fragment off its branch cut `(-∞, 1]`, that is where `z - 1` is off the negative
reals and not 0.  Here: it extends the real function, its derivative is
`1 / (√(z - 1) √(z + 1))`, and it satisfies the laws `CoshCalc` and `CoshValues` that the proofs
over the reals use, so a proof written from these laws also serves the complex numbers.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

namespace ComplexArccosh

theorem add_one_mem {z : ℂ} (h : z - 1 ∈ Complex.slitPlane) : z + 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at h ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero] at h ⊢
  rcases h with h | h
  · left; linarith
  · exact .inr h

/-- The argument of the logarithm and its conjugate have product 1. -/
theorem argument_mul (z : ℂ) :
    (z + FnC.sqrt (z - 1) * FnC.sqrt (z + 1)) * (z - FnC.sqrt (z - 1) * FnC.sqrt (z + 1)) = 1 := by
  linear_combination -(FnC.sqrt (z + 1) ^ 2) * SymDeriv.FnC.sqrt_sq (z - 1) -
    (z - 1) * SymDeriv.FnC.sqrt_sq (z + 1)

/-- Off the cut the argument of the logarithm is off the cut of the logarithm. -/
theorem argument_mem {z : ℂ} (h : z - 1 ∈ Complex.slitPlane) :
    z + FnC.sqrt (z - 1) * FnC.sqrt (z + 1) ∈ Complex.slitPlane := by
  have hm := argument_mul z
  have h0 := left_ne_zero_of_mul_eq_one hm
  have hz : z = ((z + FnC.sqrt (z - 1) * FnC.sqrt (z + 1)) +
      (z + FnC.sqrt (z - 1) * FnC.sqrt (z + 1))⁻¹) / 2 := by
    rw [eq_inv_of_mul_eq_one_right hm |>.symm]
    ring
  by_contra hw
  generalize z + FnC.sqrt (z - 1) * FnC.sqrt (z + 1) = w at *
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hw
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, w = r := ⟨w.re, Complex.ext rfl (by simpa using hw.2)⟩
  have hr : r ≤ 0 := by simpa using hw.1
  have hi : r⁻¹ ≤ 0 := inv_nonpos.2 hr
  have hz' : z = ((r + r⁻¹) / 2 : ℝ) := by rw [hz]; push_cast; rfl
  rw [hz', Complex.mem_slitPlane_iff] at h
  rcases h with h | h
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_re] at h
    linarith
  · exact h (by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_im])

/-- The derivative of `arccosh` off its cut. -/
theorem hasStrictDerivAt_arccosh {z : ℂ} (h : z - 1 ∈ Complex.slitPlane) :
    HasStrictDerivAt FnC.arccosh ((FnC.sqrt (z - 1))⁻¹ * (FnC.sqrt (z + 1))⁻¹) z := by
  have h1 := add_one_mem h
  have d1 := SymDeriv.FnC.hasStrictDerivAt_sqrt_comp ((hasStrictDerivAt_id z).sub_const 1) h
  have d2 := SymDeriv.FnC.hasStrictDerivAt_sqrt_comp ((hasStrictDerivAt_id z).add_const 1) h1
  have hw := argument_mem h
  refine (((hasStrictDerivAt_id z).add (d1.mul d2)).clog hw).congr_deriv ?_
  have h2 := SymDeriv.FnC.sqrt_ne_zero h
  have h3 := SymDeriv.FnC.sqrt_ne_zero h1
  have h4 := Complex.slitPlane_ne_zero hw
  have s1 := SymDeriv.FnC.sqrt_sq (z - 1)
  have s2 := SymDeriv.FnC.sqrt_sq (z + 1)
  simp only [id, Pi.add_apply, Pi.mul_apply] at *
  generalize FnC.sqrt (z - 1) = s at *
  generalize FnC.sqrt (z + 1) = r at *
  field_simp
  linear_combination s1 + s2

/-- On `[1, ∞)` it is the real function. -/
theorem arccosh_ofReal {x : ℝ} (h : 1 ≤ x) : FnC.arccosh x = (Real.arcosh x : ℂ) := by
  have hs : ∀ y : ℝ, 0 ≤ y → FnC.sqrt (y : ℂ) = (Real.sqrt y : ℂ) := by
    intro y hy
    rw [FnC.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow hy]
    norm_num
  have h1 : FnC.sqrt ((x : ℂ) - 1) = (Real.sqrt (x - 1) : ℂ) := by
    rw [← hs _ (by linarith)]; push_cast; rfl
  have h2 : FnC.sqrt ((x : ℂ) + 1) = (Real.sqrt (x + 1) : ℂ) := by
    rw [← hs _ (by linarith)]; push_cast; rfl
  have h3 : Real.sqrt (x - 1) * Real.sqrt (x + 1) = Real.sqrt (x ^ 2 - 1) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  have h4 : 0 ≤ x + Real.sqrt (x ^ 2 - 1) := by positivity
  rw [FnC.arccosh, h1, h2, Real.arcosh, Complex.ofReal_log h4, ← h3]
  push_cast
  rfl

theorem exp_arccosh (z : ℂ) :
    Complex.exp (FnC.arccosh z) = z + FnC.sqrt (z - 1) * FnC.sqrt (z + 1) ∧
      Complex.exp (-FnC.arccosh z) = z - FnC.sqrt (z - 1) * FnC.sqrt (z + 1) := by
  have hm := argument_mul z
  have h1 : Complex.exp (FnC.arccosh z) = z + FnC.sqrt (z - 1) * FnC.sqrt (z + 1) :=
    Complex.exp_log (left_ne_zero_of_mul_eq_one hm)
  exact ⟨h1, by rw [Complex.exp_neg, h1]; exact (eq_inv_of_mul_eq_one_right hm).symm⟩

theorem cosh_arccosh (z : ℂ) : Complex.cosh (FnC.arccosh z) = z := by
  obtain ⟨h1, h2⟩ := exp_arccosh z
  rw [Complex.cosh, h1, h2]
  ring

theorem sinh_arccosh (z : ℂ) :
    Complex.sinh (FnC.arccosh z) = FnC.sqrt (z - 1) * FnC.sqrt (z + 1) := by
  obtain ⟨h1, h2⟩ := exp_arccosh z
  rw [Complex.sinh, h1, h2]
  ring

end ComplexArccosh

theorem CoshCalc.complex : CoshCalc Interp.complex where
  zero h := by
    have h : (0 : ℂ) - 1 ∈ Complex.slitPlane := h
    rw [Complex.mem_slitPlane_iff] at h
    norm_num at h
  root u h := by
    have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
    have h1 := ComplexArccosh.add_one_mem h
    have h : u - 1 ∈ Complex.slitPlane := h
    rw [sub_eq_neg_add] at h
    rw [add_comm] at h1
    exact ⟨⟨h2, .inl h⟩, ⟨h2, .inl h1⟩, Complex.slitPlane_ne_zero h1⟩
  arccosh u h _ := by
    have := (ComplexArccosh.hasStrictDerivAt_arccosh h).hasDerivAt
    rw [sub_eq_neg_add, add_comm u 1] at this
    exact this
  nhds u h _ := (continuous_id.sub continuous_const).continuousAt.eventually
    (Complex.isOpen_slitPlane.mem_nhds h)
  ne f _ t h _ _ := by
    have h : f t - 1 ∈ Complex.slitPlane := h.self_of_nhds
    rw [neg_add_eq_sub]
    exact Complex.slitPlane_ne_zero h

theorem CoshValues.complex : CoshValues Interp.complex where
  cosh_arccosh u _ := ComplexArccosh.cosh_arccosh u
  sinh_arccosh u _ := by
    have := ComplexArccosh.sinh_arccosh u
    rw [sub_eq_neg_add, add_comm u 1] at this
    exact this

end OSR.FractionalPower
