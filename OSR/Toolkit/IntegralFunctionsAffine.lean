module

public import OSR.Toolkit.IntegralFunctions

@[expose] public section

/-! # `Si`, `Ci`, `Shi`, `Chi`, and `Ei` at an affine argument

The derivative of `G (a + b x)` for the functions of `IntegralCalc`, with and without the quotient,
and that of a power of an affine function in the form that the reduction rules use. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_add_mul (a b t : 𝕜) : HasDerivAt (fun v => a + b * v) b t := by
  simpa using ((hasDerivAt_id' t).const_mul b).const_add a

/-- The chain rule for `f (a + b x)`. -/
theorem hasDerivAt_affine_arg {f f' : 𝕜 → 𝕜} (h : ∀ z, HasDerivAt f (f' z) z) (a b t : 𝕜) :
    HasDerivAt (fun v => f (a + b * v)) (f' (a + b * t) * b) t :=
  (h _).comp t (hasDerivAt_add_mul a b t)

variable {I : Interp 𝕜} {P : PowerExt I} {s : OMSymbol} {G f : 𝕜 → 𝕜} {D : Set 𝕜}

/-- The derivative of `G (a + b x)`, also where `a + b x = 0`. -/
theorem IntegralCalc.affine_mul (ic : IntegralCalc I s G f D) {a b t : 𝕜} (hD : a + b * t ∈ D) :
    ∃ G', HasDerivAt (fun v => G (a + b * v)) (G' * b) t ∧ G' * (a + b * t) = f (a + b * t) := by
  obtain ⟨G', hG, hf⟩ := ic.deriv _ hD
  exact ⟨G', hG.comp t (hasDerivAt_add_mul a b t), hf⟩

/-- The derivative of `G (a + b x)` where `a + b x ≠ 0`. -/
theorem IntegralCalc.affine (ic : IntegralCalc I s G f D) {a b t : 𝕜} (hD : a + b * t ∈ D)
    (h0 : a + b * t ≠ 0) :
    HasDerivAt (fun v => G (a + b * v)) (f (a + b * t) * (a + b * t)⁻¹ * b) t := by
  obtain ⟨G', hG, hf⟩ := ic.affine_mul hD
  exact hG.congr_deriv (by rw [← hf, mul_inv_cancel_right₀ h0])

/-- `u ^ m = u ^ (m - 1) u`, and the derivative of `(a + b x) ^ m`. -/
theorem power_down (K : PowerCalc I P) {a b m t : 𝕜} (hp : P.powDefined (a + b * t) m) :
    P.pow (a + b * t) m = P.pow (a + b * t) (m + -1) * (a + b * t) ∧
      HasDerivAt (fun v => P.pow (a + b * v) m) (m * P.pow (a + b * t) (m + -1) * b) t := by
  refine ⟨?_, (K.hasDerivAt_comp (f := fun v => a + b * v) hp
    (hasDerivAt_add_mul a b t)).congr_deriv (by rw [sub_eq_add_neg])⟩
  rw [K.pow_eq 1 (K.ne_zero _ _ hp) (show m = m + -1 + ((1 : ℤ) : 𝕜) by push_cast; ring), zpow_one]

/-- `u ^ (m + 1) = u ^ m u`, and the derivative of `(a + b x) ^ (m + 1)`. -/
theorem power_up (K : PowerCalc I P) {a b m t : 𝕜} (hp : P.powDefined (a + b * t) m) :
    P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ∧
      HasDerivAt (fun v => P.pow (a + b * v) (m + 1)) ((m + 1) * P.pow (a + b * t) m * b) t := by
  refine ⟨by simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp),
    (K.hasDerivAt_comp (f := fun v => a + b * v) (by simpa using K.shift_defined _ m 1 hp)
      (hasDerivAt_add_mul a b t)).congr_deriv (by rw [add_sub_cancel_right])⟩

theorem lt_neg_one_add_one_ne_real {m : ℝ} (h : m < -1) : m + 1 ≠ 0 := by intro h1; linarith

theorem lt_neg_one_add_one_ne_complex {E : Ext ℂ} {m : ℂ}
    (h : (Interp.complex.withExt E).lt m (-1)) : m + 1 ≠ 0 := by
  intro h1
  have h2 : m.re < (-1 : ℂ).re := h.2.2
  have h3 := congrArg Complex.re h1
  simp at h2 h3
  linarith

end OSR.Toolkit
