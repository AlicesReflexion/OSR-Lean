/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.md in this folder.
Authors: Bastiaan J Braams

Modified for OSR-Lean: see NOTICE.md in this folder.
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Primitives of entire functions along segments

`primitive f z` is `∫₀^z f`, taken along the segment from `0` to `z`; for an
entire `f` its derivative is `f`.
-/

noncomputable section

open Complex Set MeasureTheory

namespace OSR.ThirdParty.LeanDLMF

/-- Integrating a complex derivative on a straight segment recovers the endpoint difference. -/
theorem mul_integral_comp_mul_eq_sub {f g : ℂ → ℂ}
    (hg : ∀ z, HasDerivAt g (f z) z) (z : ℂ) :
    z * (∫ t : ℝ in 0..1, f (t * z)) = g z - g 0 := by
  have hgd : Differentiable ℂ g := fun w => (hg w).differentiableAt
  have he : deriv g = f := funext fun w => (hg w).deriv
  have hf : Continuous f := he ▸ hgd.deriv.continuous
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => g (u * z)) (z * f (t * z)) t := by
    simpa [mul_comm] using
      ((hg (t * z)).comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const z)).comp_ofReal
  have hi : IntervalIntegrable (fun t : ℝ => z * f (t * z)) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => z * f (t * z))).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  simpa [intervalIntegral.integral_const_mul] using h

/-- The normalized straight-segment integral of an entire function differentiates to it. -/
theorem hasDerivAt_mul_integral_comp_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasDerivAt (fun w : ℂ => w * (∫ t : ℝ in 0..1, f (t * w))) (f z) z := by
  obtain ⟨g, hg⟩ := hf.isExactOn_univ
  have hg' (w : ℂ) := hg w (mem_univ w)
  have he : (fun w : ℂ => w * (∫ t : ℝ in 0..1, f (t * w))) = fun w => g w - g 0 :=
    funext (mul_integral_comp_mul_eq_sub hg')
  rw [he]
  exact (hg' z).sub_const _

/-- The primitive `z ↦ ∫_{[0, z]} f(w) dw` based at `0`, integrating along straight segments;
for entire `f` it is the antiderivative vanishing at `0`. -/
def primitive (f : ℂ → ℂ) (z : ℂ) : ℂ := z * ∫ t : ℝ in 0..1, f (t * z)

/-- Entire integrands have the expected derivative under the straight-segment convention. -/
theorem hasDerivAt_primitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasDerivAt (primitive f) (f z) z :=
  hasDerivAt_mul_integral_comp_mul hf z

/-- The straight-segment convention agrees with interval integration on the real axis. -/
theorem primitive_ofReal (f : ℂ → ℂ) (x : ℝ) :
    primitive f x = ∫ t : ℝ in 0..x, f t := by
  have h := intervalIntegral.smul_integral_comp_mul_right (fun t : ℝ => f t) (a := 0) (b := 1) x
  simpa [primitive, Complex.real_smul] using h

end OSR.ThirdParty.LeanDLMF
