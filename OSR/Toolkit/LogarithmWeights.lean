module

public import OSR.Toolkit.LogarithmParts

@[expose] public section

/-!
# The substitution `y = ln(c x ^ n)` with a locally constant factor

`∫ H(ln(c x ^ n)) dx` becomes `x/(c x ^ n)^(1/n)` times an integral of `exp(y/n) H(y)`: the factor in
front is locally constant, since `(c x ^ n) ^ q = exp(q ln(c x ^ n))` where the logarithm is
differentiable.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `ln(c x ^ n)` is strictly differentiable where it is defined all around. -/
theorem strict_ln_pow {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (L : LogCalc I) {c n t : 𝕜} (hp : ∀ᶠ v in 𝓝 t, P.powDefined v n)
    (hl : ∀ᶠ v in 𝓝 t, I.lnDefined (c * P.pow v n)) :
    HasStrictDerivAt (fun v => I.ln (c * P.pow v n)) (n * t⁻¹) t :=
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun v => n * v⁻¹)
    (hp.and hl |>.mono fun _ hv => ln_pow_deriv K L hv.1 hv.2)
    (continuousAt_const.mul (continuousAt_inv₀ (K.ne_zero _ _ hp.self_of_nhds)))

/-- Over ℝ a number with a logarithm is the base of an exponential function. -/
theorem hasExp_of_ln_real (E : Ext ℝ) (u : ℝ) (h : (Interp.real.withExt E).lnDefined u) :
    HasExp (Interp.real.withExt E) (PowerExt.realWith E) u :=
  (LogAt.real h).hasExp

/-- Over ℂ, off the cut, too. -/
theorem hasExp_of_ln_offLog (E : Ext ℂ) (u : ℂ) (h : (offLog E).lnDefined u) :
    HasExp (offLog E) (offLogPower E) u :=
  ⟨h, fun p => ⟨.inl h, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h) p⟩⟩

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `W/(N z ^ q)` is locally constant if `W' = w W/x`, `z' = n z/x`, and `q n = w`. -/
theorem deriv_weight (K : PowerCalc I P) (A : PowerAlg I P) {W z : 𝕜 → 𝕜} {w n q t : 𝕜} (N : 𝕜)
    (hW : HasDerivAt W (w * W t * t⁻¹) t) (hz : HasDerivAt z (n * z t * t⁻¹) t)
    (hq : P.powDefined (z t) q) (h : q * n = w) :
    HasDerivAt (fun v => W v * (N * P.pow (z v) q)⁻¹) 0 t := by
  have h1 := A.ne_zero _ _ hq
  have h2 := K.ne_zero _ _ hq
  have h3 := ((deriv_pow_comp K hz hq).fun_inv h1).const_mul N⁻¹
  refine hasDerivAt_form (hW.mul h3) (fun v => by simp only [mul_inv, Pi.mul_apply]) ?_
  rw [← h]
  field_simp
  ring

/-- `c x ^ n`. -/
theorem deriv_mul_pow (K : PowerCalc I P) (c : 𝕜) {n t : 𝕜} (hp : P.powDefined t n) :
    HasDerivAt (fun v => c * P.pow v n) (n * (c * P.pow t n) * t⁻¹) t :=
  ((K.hasDerivAt_var hp).const_mul c).congr_deriv (by ring)

end OSR.Toolkit
