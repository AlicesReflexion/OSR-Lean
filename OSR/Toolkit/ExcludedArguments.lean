module

public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.IntegralFunctions

@[expose] public section

/-!
# Integral functions of an argument that is not zero

`SinIntegral` and its siblings have the derivative `f z / z`, so Rubi's rules for them leave out the
zeros of the argument (`OSR.Toolkit.ExcludedPoints`).

* `IntegralCalc.linear_arg`: the derivative at `c + d x`.
* `hasDerivAt_linear_comp`: the derivative of `F (a + b x)`.
* `hasDerivAt_log_arg`: the derivative of `d (a + b ln (c xⁿ))`.
* `eventually_ne_zero_log`: the zeros of `a + b ln (c xⁿ)` are isolated.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem hasDerivAt_linear_comp {F : 𝕜 → 𝕜} {F' a b t : 𝕜} (h : HasDerivAt F F' (a + b * t)) :
    HasDerivAt (fun v => F (a + b * v)) (F' * b) t :=
  h.comp t (by simpa using ((hasDerivAt_id' t).const_mul b).const_add a)

theorem IntegralCalc.linear_arg {s : OMSymbol} {G f : 𝕜 → 𝕜} {D : Set 𝕜}
    (ic : IntegralCalc I s G f D) {c d t : 𝕜} (hD : c + d * t ∈ D) (hu : c + d * t ≠ 0) :
    HasDerivAt (fun v => G (c + d * v)) (f (c + d * t) * (c + d * t)⁻¹ * d) t := by
  obtain ⟨G', hG, hf⟩ := ic.deriv _ hD
  have h := hasDerivAt_linear_comp hG
  rwa [show G' = f (c + d * t) * (c + d * t)⁻¹ by rw [← hf, mul_inv_cancel_right₀ hu]] at h

theorem hasDerivAt_log_arg (K : PowerCalc I P) (Lc : LogCalc I) {a b c d n t : 𝕜}
    (hp : P.powDefined t n) (hl : I.lnDefined (c * P.pow t n)) :
    HasDerivAt (fun v => d * (a + b * I.ln (c * P.pow v n))) (b * d * n * t⁻¹) t := by
  have hc := Lc.ln_ne _ hl
  have hc0 := left_ne_zero_of_mul hc
  have hx0 := right_ne_zero_of_mul hc
  have ht := K.ne_zero _ _ hp
  refine ((((Lc.ln _ hl).comp t ((K.hasDerivAt_var hp).const_mul c)).const_mul b).const_add
    a).const_mul d |>.congr_deriv ?_
  field_simp

theorem eventually_ne_zero_log (K : PowerCalc I P) (Lc : LogCalc I) {a b c n t : 𝕜} (hb : b ≠ 0)
    (hn : n ≠ 0) (hp : P.powDefined t n) (hl : I.lnDefined (c * P.pow t n)) :
    ∀ᶠ v in 𝓝[≠] t, a + b * I.ln (c * P.pow v n) ≠ 0 := by
  have ht := K.ne_zero _ _ hp
  have hc := Lc.ln_ne _ hl
  have h := (((Lc.ln _ hl).comp t ((K.hasDerivAt_var hp).const_mul c)).const_mul b).const_add a
  exact eventually_ne_zero_of_hasDerivAt h fun _ =>
    mul_ne_zero hb (mul_ne_zero (inv_ne_zero hc) (mul_ne_zero (left_ne_zero_of_mul hc)
      (div_ne_zero (mul_ne_zero hn (right_ne_zero_of_mul hc)) ht)))

end OSR.Toolkit
