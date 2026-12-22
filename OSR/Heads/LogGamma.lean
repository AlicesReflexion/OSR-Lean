module

public import OSR.HeadSemantics
public import OSR.Toolkit.PolyGamma

@[expose] public section

/-!
# `LogGamma`

The logarithmic gamma function `LogGamma[z] = ∫_1^z ψ(t) dt`, with the digamma function `ψ = Γ'/Γ` and
the integral along the segment from `1` to `z`; it is `PolyGamma[-1, z]`.  Its exponential is `Γ(z)`
(`exp_negPolyGamma_zero`), but it is not `log Γ(z)`, whose cuts it does not have.

Over ℂ it is defined off the cut `(-∞, 0]`; over ℝ for `x > 0`, where it is `log Γ(x)`
(`realLogGamma_eq`).  For `x < 0` Mathematica's value is not real.  `complexLogGamma_ofReal` says that the
complex function extends the real one.

Convention: Mathematica's `LogGamma` (reference.wolfram.com/language/ref/LogGamma.html).
Checked numerically with Wolfram Engine 15.0: `LogGamma[z]` minus the formula is below `1e-11` at
`z = 0.4, 2.7, -1.3+0.4i, -0.6-1.1i, -3.2-0.3i, 2+3i`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- `log Γ(x)` over ℝ. -/
noncomputable def realLogGamma (x : ℝ) : ℝ := realPolyGamma (-1) x

/-- The logarithmic gamma function over ℂ. -/
noncomputable def complexLogGamma (z : ℂ) : ℂ := complexPolyGamma (-1) z

theorem neg_one_mem_domain {z : ℂ} (hz : z ∈ Complex.slitPlane) : z ∈ PolyGammaDomain (-1) :=
  Or.inr ⟨⟨0, by simp⟩, hz⟩

theorem real_neg_one_mem_domain {x : ℝ} (hx : 0 < x) : x ∈ RealPolyGammaDomain (-1) :=
  Or.inr ⟨⟨0, by simp⟩, hx⟩

/-- `LogGamma' = PolyGamma[0, ·]`. -/
theorem hasDerivAt_complexLogGamma {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt complexLogGamma (complexPolyGamma 0 z) z := by
  have h := hasDerivAt_complexPolyGamma (neg_one_mem_domain hz)
  rw [neg_add_cancel] at h
  exact h

/-- `LogGamma' = PolyGamma[0, ·]` over ℝ. -/
theorem hasDerivAt_realLogGamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt realLogGamma (realPolyGamma 0 x) x := by
  have h := hasDerivAt_realPolyGamma (real_neg_one_mem_domain hx)
  rw [neg_add_cancel] at h
  exact h

/-- The complex function extends the real one. -/
theorem complexLogGamma_ofReal {x : ℝ} (hx : 0 < x) : complexLogGamma x = realLogGamma x := by
  have h := complexPolyGamma_ofReal (real_neg_one_mem_domain hx)
  push_cast at h
  exact h

/-- Its exponential is the gamma function. -/
theorem exp_complexLogGamma {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.exp (complexLogGamma z) = Complex.Gamma z := by
  have h := complexPolyGamma_neg 0 z
  rw [show -(((0 : ℕ) : ℂ) + 1) = -1 by simp] at h
  rw [complexLogGamma, h, exp_negPolyGamma_zero hz]

/-- Over ℝ it is the logarithm of the gamma function. -/
theorem realLogGamma_eq {x : ℝ} (hx : 0 < x) : realLogGamma x = Real.log (Real.Gamma x) := by
  have h := exp_complexLogGamma (z := x) (Or.inl (by simpa using hx))
  rw [complexLogGamma_ofReal hx, ← Complex.ofReal_exp, Complex.Gamma_ofReal] at h
  rw [← Complex.ofReal_injective h, Real.log_exp]

/-- RUBI's `LogGamma[z]`. -/
noncomputable def logGamma : HeadSem where
  sym := ⟨"rubi1", "LogGamma"⟩
  real := some (.point (fun xs => match xs with | [x] => realLogGamma x | _ => 0)
    (fun xs => match xs with | [x] => 0 < x | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexLogGamma z | _ => 0)
    (fun xs => match xs with | [z] => z ∈ Complex.slitPlane | _ => False))

end OSR.Heads
