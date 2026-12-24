module

public import OSR.Heads.RePolyLog
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.PolyLogArctanh

@[expose] public section

noncomputable section

/-! # Powers of `a + b arctanh (c x)` over `d + e x`, over ℝ on both sides of the cut

`OSR/Toolkit/PolyLogArctanh.lean` with `ln|·|` and the real part of the polylogarithm. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.Heads Filter Topology

variable {A v l : ℝ → ℝ} {b l' q t : ℝ}

/-- `E` reads `osr1#re_polylog[s, z]` as `rePolyLogValue s z`. -/
structure ReadsRePolyLog (E : Ext ℝ) : Prop where
  head : ∀ s z, (Interp.real.withExt E).ext.head ⟨"osr1", "re_polylog"⟩ [s, z] = rePolyLogValue s z
  dom : ∀ s z, (Interp.real.withExt E).ext.headDefined ⟨"osr1", "re_polylog"⟩ [s, z] ↔
    (s = 2 ∨ s = 3 ∨ s = 4) ∧ z ≠ 1

theorem readsRePolyLog {E : Ext ℝ} {hs : List HeadSem} (h : Heads.rePolyLog ∈ hs)
    (hE : E.Admits HeadSem.real hs) : ReadsRePolyLog E := by
  have h := hE Heads.rePolyLog h _ rfl
  simp only [Ext.Gives, Heads.rePolyLog] at h
  exact ⟨fun s z => (h [s, z]).1, fun s z => (h [s, z]).2⟩

/-- The derivatives of the three orders, for `v' = -2 q v`. -/
theorem rePolyLog_descent (hD : v t ≠ 1) (h0 : v t ≠ 0) (hv : HasDerivAt v (v t * (-(2 * q))) t)
    (e1 : Real.log (1 - v t) = l t) :
    HasDerivAt (fun x => rePolyLogValue 2 (v x)) (2 * q * l t) t ∧
      HasDerivAt (fun x => rePolyLogValue 3 (v x)) (-(2 * q * rePolyLogValue 2 (v t))) t ∧
      HasDerivAt (fun x => rePolyLogValue 4 (v x)) (-(2 * q * rePolyLogValue 3 (v t))) t := by
  refine ⟨((hasDerivAt_rePolyLogValue_two hD h0).comp t hv).congr_deriv ?_,
    ((hasDerivAt_rePolyLogValue_three hD h0).comp t hv).congr_deriv ?_,
    ((hasDerivAt_rePolyLogValue_four hD h0).comp t hv).congr_deriv ?_⟩
  · rw [e1]
    field_simp
  all_goals field_simp

theorem rePolyLog_arctanh_sq (hA : HasDerivAt A (b * q) t) (hD : v t ≠ 1) (h0 : v t ≠ 0)
    (hv : HasDerivAt v (v t * (-(2 * q))) t) (e1 : Real.log (1 - v t) = l t)
    (hl : HasDerivAt l l' t) :
    HasDerivAt (fun x => -(A x ^ 2 * l x) + b * A x * rePolyLogValue 2 (v x) +
      b ^ 2 * 2⁻¹ * rePolyLogValue 3 (v x)) (-(A t ^ 2 * l')) t := by
  obtain ⟨h1, h2, -⟩ := rePolyLog_descent hD h0 hv e1
  refine ((((hA.fun_pow 2).fun_mul hl).fun_neg.fun_add ((hA.const_mul b).fun_mul h1)).fun_add
    (h2.const_mul (b ^ 2 * 2⁻¹))).congr_deriv ?_
  push_cast
  ring

theorem rePolyLog_arctanh_cube (hA : HasDerivAt A (b * q) t) (hD : v t ≠ 1) (h0 : v t ≠ 0)
    (hv : HasDerivAt v (v t * (-(2 * q))) t) (e1 : Real.log (1 - v t) = l t)
    (hl : HasDerivAt l l' t) :
    HasDerivAt (fun x => -(A x ^ 3 * l x) + 3 * b * 2⁻¹ * A x ^ 2 * rePolyLogValue 2 (v x) +
      3 * b ^ 2 * 2⁻¹ * A x * rePolyLogValue 3 (v x) + 3 * b ^ 3 * 4⁻¹ * rePolyLogValue 4 (v x))
      (-(A t ^ 3 * l')) t := by
  obtain ⟨h1, h2, h3⟩ := rePolyLog_descent hD h0 hv e1
  refine (((((hA.fun_pow 3).fun_mul hl).fun_neg.fun_add
    (((hA.fun_pow 2).const_mul (3 * b * 2⁻¹)).fun_mul h1)).fun_add
      ((hA.const_mul (3 * b ^ 2 * 2⁻¹)).fun_mul h2)).fun_add
        (h3.const_mul (3 * b ^ 3 * 4⁻¹))).congr_deriv ?_
  push_cast
  ring

/-- `u = 2 c (d + e x) / ((c d + e) (1 + c x))` and `v = 1 - u`, wherever `u ≠ 0`. -/
theorem real_shifted_arg_abs {c d e : ℝ} (h1 : 1 + c * t ≠ 0) (h2 : 1 - c * t ≠ 0)
    (h3 : c * d + e ≠ 0) (h4 : c * d - e ≠ 0)
    (hu : 2 * c * (d + e * t) * ((1 + c * t)⁻¹ * (c * d + e)⁻¹) ≠ 0) :
    1 + -(2 * c * (d + e * t) * ((1 + c * t)⁻¹ * (c * d + e)⁻¹)) ≠ 0 ∧
      HasDerivAt (fun x => 1 + -(2 * c * (d + e * x) * ((1 + c * x)⁻¹ * (c * d + e)⁻¹)))
        ((1 + -(2 * c * (d + e * t) * ((1 + c * t)⁻¹ * (c * d + e)⁻¹))) *
          -(2 * (c * (1 - (c * t) ^ 2)⁻¹))) t ∧
      HasDerivAt (fun x => Real.log (2 * c * (d + e * x) * ((1 + c * x)⁻¹ * (c * d + e)⁻¹)))
        (e * (d + e * t)⁻¹ - c * (1 + c * t)⁻¹) t :=
  shifted_arg (I := { Interp.real with lnDefined := fun z => z ≠ 0 })
    (fun _ hz => ⟨hz, Real.hasDerivAt_log hz⟩) h1 h2 h3 h4 hu

end OSR.Toolkit
