module

public import OSR.Heads.PolyLog

@[expose] public section

/-!
# `re_polylog` (provisional name)

The real part of the principal polylogarithm `Li_n z`, for real `z ≠ 1` and the orders `n = 2, 3, 4`.
Two arguments, the order first.  Over ℝ only.

Where `z < 1` the polylogarithm is real, and this is `PolyLog`.  For `z > 1`, on the branch cut, the
two limits of `Li_n` from above and from below are complex conjugates, so they have the same real part.
It is written here with the inversion formula (DLMF 25.12.4 for `n = 2`), where `l = ln z`:

* `Re Li_2 z = π^2/3 - l^2/2 - Li_2 (1/z)`
* `Re Li_3 z = Li_3 (1/z) + π^2 l/3 - l^3/6`
* `Re Li_4 z = -Li_4 (1/z) + π^4/45 + π^2 l^2/6 - l^4/24`

`OSR/Toolkit/RePolyLogLimit.lean` proves that these are the limits of `Re (Li_n w)` for non-real `w → z`.

The point `z = 1` is left out: `Li_2` has no derivative there.  So the function has a derivative wherever
it is defined: `-ln|1 - z|/z` for `n = 2` and `Re Li_(n-1) z / z` for `n = 3, 4` (at `z ≠ 0`).

RUBI has no such symbol: it writes `PolyLog[n, z]`, which is complex for `z > 1`, and the imaginary parts
of its result add up to a constant on each side of the cut.
-/

namespace OSR.Heads

open Filter Topology

/-- The real part of the polylogarithm of order `2`, `3`, or `4` at a real point. -/
noncomputable def rePolyLogValue (s z : ℝ) : ℝ :=
  if z < 1 then realPolyLog s z
  else if s = 2 then Real.pi ^ 2 / 3 - Real.log z ^ 2 / 2 - realPolyLog 2 z⁻¹
  else if s = 3 then realPolyLog 3 z⁻¹ + Real.pi ^ 2 / 3 * Real.log z - Real.log z ^ 3 / 6
  else if s = 4 then -realPolyLog 4 z⁻¹ + Real.pi ^ 4 / 45 + Real.pi ^ 2 / 6 * Real.log z ^ 2 -
    Real.log z ^ 4 / 24
  else 0

/-- For `z < 1` this is `PolyLog`. -/
theorem rePolyLogValue_of_lt (s : ℝ) {z : ℝ} (hz : z < 1) : rePolyLogValue s z = realPolyLog s z :=
  ite_eq_left hz

theorem rePolyLogValue_two {z : ℝ} (hz : 1 < z) : rePolyLogValue 2 z =
    Real.pi ^ 2 / 3 - Real.log z ^ 2 / 2 - realPolyLog 2 z⁻¹ := by
  simp [rePolyLogValue, hz.not_gt]

theorem rePolyLogValue_three {z : ℝ} (hz : 1 < z) : rePolyLogValue 3 z =
    realPolyLog 3 z⁻¹ + Real.pi ^ 2 / 3 * Real.log z - Real.log z ^ 3 / 6 := by
  norm_num [rePolyLogValue, hz.not_gt]

theorem rePolyLogValue_four {z : ℝ} (hz : 1 < z) : rePolyLogValue 4 z =
    -realPolyLog 4 z⁻¹ + Real.pi ^ 4 / 45 + Real.pi ^ 2 / 6 * Real.log z ^ 2 -
      Real.log z ^ 4 / 24 := by
  norm_num [rePolyLogValue, hz.not_gt]

theorem hasDerivAt_realPolyLog_inv (s : ℝ) {z : ℝ} (hz : 1 < z) :
    HasDerivAt (fun v => realPolyLog s v⁻¹) (-(realPolyLog (s - 1) z⁻¹ / z)) z := by
  have h0 : z ≠ 0 := by linarith
  refine ((hasDerivAt_realPolyLog s (inv_lt_one_of_one_lt₀ hz) (inv_ne_zero h0)).comp z
    (hasDerivAt_inv h0)).congr_deriv ?_
  field_simp

/-- Order 2: the derivative is `-ln|1 - z|/z` on both sides of `1` (`Real.log` is `ln|·|`). -/
theorem hasDerivAt_rePolyLogValue_two {z : ℝ} (hz : z ≠ 1) (h0 : z ≠ 0) :
    HasDerivAt (rePolyLogValue 2) (-Real.log (1 - z) / z) z := by
  rcases hz.lt_or_gt with h | h
  · refine ((hasDerivAt_realPolyLog 2 h h0).congr_deriv ?_).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun v hv => rePolyLogValue_of_lt 2 hv)
    rw [show (2 : ℝ) - 1 = 1 by norm_num, realPolyLog_one h]
  · refine (((((Real.hasDerivAt_log h0).fun_pow 2).div_const 2).const_sub (Real.pi ^ 2 / 3)).fun_sub
      (hasDerivAt_realPolyLog_inv 2 h)).congr_deriv ?_ |>.congr_of_eventuallyEq
        ((lt_mem_nhds h).mono fun v hv => rePolyLogValue_two hv)
    have h1 : Real.log (1 - z⁻¹) = Real.log (1 - z) - Real.log z := by
      rw [← Real.log_neg_eq_log (1 - z), ← Real.log_div (by linarith) h0]
      congr 1
      field_simp
      ring
    rw [show (2 : ℝ) - 1 = 1 by norm_num, realPolyLog_one (inv_lt_one_of_one_lt₀ h), h1]
    field_simp
    ring

theorem hasDerivAt_rePolyLogValue_three {z : ℝ} (hz : z ≠ 1) (h0 : z ≠ 0) :
    HasDerivAt (rePolyLogValue 3) (rePolyLogValue 2 z / z) z := by
  rcases hz.lt_or_gt with h | h
  · refine ((hasDerivAt_realPolyLog 3 h h0).congr_deriv ?_).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun v hv => rePolyLogValue_of_lt 3 hv)
    rw [show (3 : ℝ) - 1 = 2 by norm_num, rePolyLogValue_of_lt 2 h]
  · have hl := Real.hasDerivAt_log h0
    refine (((hasDerivAt_realPolyLog_inv 3 h).fun_add (hl.const_mul (Real.pi ^ 2 / 3))).fun_sub
      ((hl.fun_pow 3).div_const 6)).congr_deriv ?_ |>.congr_of_eventuallyEq
        ((lt_mem_nhds h).mono fun v hv => rePolyLogValue_three hv)
    rw [show (3 : ℝ) - 1 = 2 by norm_num, rePolyLogValue_two h]
    field_simp
    ring

theorem hasDerivAt_rePolyLogValue_four {z : ℝ} (hz : z ≠ 1) (h0 : z ≠ 0) :
    HasDerivAt (rePolyLogValue 4) (rePolyLogValue 3 z / z) z := by
  rcases hz.lt_or_gt with h | h
  · refine ((hasDerivAt_realPolyLog 4 h h0).congr_deriv ?_).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun v hv => rePolyLogValue_of_lt 4 hv)
    rw [show (4 : ℝ) - 1 = 3 by norm_num, rePolyLogValue_of_lt 3 h]
  · have hl := Real.hasDerivAt_log h0
    refine ((((hasDerivAt_realPolyLog_inv 4 h).fun_neg.add_const (Real.pi ^ 4 / 45)).fun_add
      ((hl.fun_pow 2).const_mul (Real.pi ^ 2 / 6))).fun_sub
        ((hl.fun_pow 4).div_const 24)).congr_deriv ?_ |>.congr_of_eventuallyEq
          ((lt_mem_nhds h).mono fun v hv => rePolyLogValue_four hv)
    rw [show (4 : ℝ) - 1 = 3 by norm_num, rePolyLogValue_three h]
    field_simp
    ring

/-- `Re PolyLog[n, z]` for real `z ≠ 1` and `n = 2, 3, 4`. -/
noncomputable def rePolyLog : HeadSem where
  sym := ⟨"osr1", "re_polylog"⟩
  real := some (.point (fun xs => match xs with | [s, z] => rePolyLogValue s z | _ => 0)
    (fun xs => match xs with | [s, z] => (s = 2 ∨ s = 3 ∨ s = 4) ∧ z ≠ 1 | _ => False))
  complex := none

end OSR.Heads
