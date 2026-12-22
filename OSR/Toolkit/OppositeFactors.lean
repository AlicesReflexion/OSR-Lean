module

public import OSR.Toolkit.EllipticRatio
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Two linear factors in the sine whose product is a multiple of the squared cosine

`(a + b s) (c + d s) = a c (1 - s ^ 2)` if `a ^ 2 = b ^ 2`, `c ^ 2 = d ^ 2` and `b c ≠ a d`.  With
`ratio_const` the quotient `√(a + b sin u) √(c + d sin u)/cos u` is locally constant. -/

namespace OSR.Toolkit

open Filter Topology

/-- The constants of two factors `a + b s` and `c + d s` with product `a c (1 - s ^ 2)`. -/
theorem opposite_factors {a b c d : ℝ} (h1 : b * c + -(a * d) ≠ 0) (h2 : a ^ 2 + -b ^ 2 = 0)
    (h3 : c ^ 2 + -d ^ 2 = 0) (s : ℝ) :
    (a + b * s) * (c + d * s) = a * c * (1 - s ^ 2) := by
  have h4 : b * c + a * d = 0 := (mul_eq_zero.1 (show (b * c + -(a * d)) * (b * c + a * d) = 0 by
    linear_combination -c ^ 2 * h2 + a ^ 2 * h3)).resolve_left h1
  have h5 : b * d + a * c = 0 := by
    by_cases hd : d = 0
    · have hc : c = 0 := by simpa [hd] using h3
      simp [hd, hc]
    · refine (mul_eq_zero.1 (show d * (b * d + a * c) = 0 by
        linear_combination c * h4 - b * h3)).resolve_left hd
  linear_combination s * h4 + s ^ 2 * h5

/-- The zeros of `sin (e + f x)` and `cos (e + f x)` are isolated. -/
theorem sin_cos_isolated (e : ℝ) {f : ℝ} (hf : f ≠ 0) (t : ℝ) :
    ∀ᶠ v in 𝓝[≠] t, Real.sin (e + f * v) ≠ 0 ∧ Real.cos (e + f * v) ≠ 0 := by
  refine .and ?_ (cos_isolated e hf t)
  have h := cos_isolated (e - Real.pi / 2) hf t
  refine h.mono fun v hv => ?_
  rwa [show e - Real.pi / 2 + f * v = e + f * v - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two] at hv

/-- The cotangent is not `0` where the sine and the cosine are not. -/
theorem cot_ne_zero {u : ℝ} (h : Real.sin u ≠ 0 ∧ Real.cos u ≠ 0) : Real.cot u ≠ 0 := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_ne_zero h.2 h.1

end OSR.Toolkit
