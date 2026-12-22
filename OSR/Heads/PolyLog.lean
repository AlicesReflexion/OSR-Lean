module

public import OSR.HeadSemantics
public import OSR.ThirdParty.LeanDLMF.PolylogContinuation
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-!
# `PolyLog`

`Li_s z`, the polylogarithm of order `s`: the analytic continuation of `∑_{n ≥ 1} z^n / n^s`
from the unit disk.  Two arguments, the order first.

Domain.  Over ℂ, `Li_s z` is defined for every order `s` and every `z` off the branch cut
`[1, ∞)`.  Over ℝ it is defined for `x < 1`.  Both leave out the points `z ≥ 1`:
`z = 1`, where the value (`ζ(s)` for `s > 1`) exists but the function has no derivative
or none that the rules could use, and the cut, where Mathematica takes the limit from
below.  For orders `0, -1, -2, …` the function is rational with its only pole at `1`, and
Mathematica defines it for `z > 1` too; that part is left out here.  So the function has a
derivative wherever it is defined.  `complexPolyLog_ofReal` says that the complex function
extends the real one.

Convention: Mathematica's `PolyLog[n, z]`.  Checked numerically with Wolfram
Engine 15.0.  `z/Γ(s) ∫_0^∞ x^(s-1) e^(-x)/(1 - z e^(-x)) dx`, which is the definition for
`Re s > 0`, agrees at `(s, z) = (2, 0.5), (2, -3), (3, -7.5), (2, 1.5±0.5i), (2.5, 3±0.01i),
(1.3+0.7i, -2+i), (1, 0.7), (1, 4+2i)`; the series agrees at `(-0.5, 0.5), (-1.5, -0.4+0.3i),
(0, 0.6), (-2, -0.5)`; and `z d/dz` lowers the order by one at `(0.5, -3+2i), (-0.7, 4-i),
(-1, -2.5)`.
The three-argument form `PolyLog[n, p, z]` has no meaning here.
-/

namespace OSR.Heads

open OSR.ThirdParty.LeanDLMF

/-! ### Over ℂ -/

/-- The complex plane without the branch cut `[1, ∞)` of the polylogarithm. -/
def polyLogPlane : Set ℂ := {z | z.im ≠ 0 ∨ z.re < 1}

/-- The complex polylogarithm of order `s`. -/
noncomputable def complexPolyLog (s z : ℂ) : ℂ := polylog s z

/-- In the unit disk the polylogarithm is its series. -/
theorem hasSum_complexPolyLog (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ s) (complexPolyLog s z) :=
  hasSum_polylog hz

theorem hasDerivAt_complexPolyLog (s : ℂ) {z : ℂ} (hz : z ∈ polyLogPlane) (h0 : z ≠ 0) :
    HasDerivAt (complexPolyLog s) (complexPolyLog (s - 1) z / z) z :=
  hasDerivAt_polylog s hz h0

theorem differentiableAt_complexPolyLog (s : ℂ) {z : ℂ} (hz : z ∈ polyLogPlane) :
    DifferentiableAt ℂ (complexPolyLog s) z :=
  (analyticOnNhd_polylog s z hz).differentiableAt

theorem complexPolyLog_zero_right (s : ℂ) : complexPolyLog s 0 = 0 := by
  have h := hasSum_complexPolyLog s (z := 0) (by simp)
  exact h.unique (by simp)

theorem complexPolyLog_zero_left {z : ℂ} (hz : z ∈ polyLogPlane) :
    complexPolyLog 0 z = z / (1 - z) := polylog_zero_order hz

/-- `Li_1 z = -log (1 - z)`. -/
theorem complexPolyLog_one {z : ℂ} (hz : z ∈ polyLogPlane) :
    complexPolyLog 1 z = -Complex.log (1 - z) := polylog_one_eq_neg_log hz

/-- `Li` of the conjugates is the conjugate of `Li`. -/
theorem complexPolyLog_conj (s : ℂ) {z : ℂ} (hz : z ∈ polyLogPlane) :
    complexPolyLog (starRingEnd ℂ s) (starRingEnd ℂ z) = starRingEnd ℂ (complexPolyLog s z) := by
  have hm : ∀ w ∈ slitOne, starRingEnd ℂ w ∈ slitOne := fun w hw => by
    simpa [mem_slitOne_iff] using hw
  have h := eqOn_slitOne_of_eq_on_ball (F := polylog (starRingEnd ℂ s))
    (G := fun w => starRingEnd ℂ (polylog s (starRingEnd ℂ w))) (analyticOnNhd_polylog _)
    (DifferentiableOn.analyticOnNhd (fun w hw => ?_) isOpen_slitOne) (fun w hw => ?_) (hm z hz)
  · simpa [complexPolyLog] using h
  · have := (analyticOnNhd_polylog s _ (hm w hw)).differentiableAt.conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  · refine (hasSum_polylog hw).unique ?_
    have := (hasSum_polylog (s := s) (z := starRingEnd ℂ w) (by simpa using hw)).map
      (starRingEnd ℂ) Complex.continuous_conj
    refine this.congr_fun fun n => ?_
    have hn : ((n : ℂ) + 1).arg ≠ Real.pi := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.arg_ofReal_of_nonneg (by positivity)]
      exact Real.pi_pos.ne
    have hc := Complex.cpow_conj ((n : ℂ) + 1) s hn
    simp only [map_add, map_natCast, map_one] at hc
    simp [hc]

/-! ### Over ℝ -/

/-- The real polylogarithm of order `s`. -/
noncomputable def realPolyLog (s x : ℝ) : ℝ := (complexPolyLog s x).re

theorem ofReal_mem_polyLogPlane {x : ℝ} : (x : ℂ) ∈ polyLogPlane ↔ x < 1 := by
  simp [polyLogPlane]

/-- The complex function extends the real one. -/
theorem complexPolyLog_ofReal (s : ℝ) {x : ℝ} (hx : x < 1) :
    complexPolyLog s x = realPolyLog s x := by
  have h := complexPolyLog_conj s (ofReal_mem_polyLogPlane.2 hx)
  rw [Complex.conj_ofReal, Complex.conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm

theorem hasDerivAt_realPolyLog (s : ℝ) {x : ℝ} (hx : x < 1) (h0 : x ≠ 0) :
    HasDerivAt (realPolyLog s) (realPolyLog (s - 1) x / x) x := by
  have h := (hasDerivAt_complexPolyLog s (ofReal_mem_polyLogPlane.2 hx)
    (Complex.ofReal_ne_zero.2 h0)).real_of_complex
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, complexPolyLog_ofReal _ hx,
    ← Complex.ofReal_div, Complex.ofReal_re] at h
  exact h

theorem realPolyLog_zero_left {x : ℝ} (hx : x < 1) : realPolyLog 0 x = x / (1 - x) := by
  have h := complexPolyLog_zero_left (ofReal_mem_polyLogPlane.2 hx)
  rw [← Complex.ofReal_zero, complexPolyLog_ofReal _ hx] at h
  exact_mod_cast h

/-- `Li_1 x = -log (1 - x)`. -/
theorem realPolyLog_one {x : ℝ} (hx : x < 1) : realPolyLog 1 x = -Real.log (1 - x) := by
  have h := complexPolyLog_one (ofReal_mem_polyLogPlane.2 hx)
  rw [← Complex.ofReal_one, complexPolyLog_ofReal _ hx, ← Complex.ofReal_sub,
    ← Complex.ofReal_log (by linarith)] at h
  exact_mod_cast h

theorem realPolyLog_zero_right (s : ℝ) : realPolyLog s 0 = 0 := by
  simp [realPolyLog, complexPolyLog_zero_right]

/-- RUBI's `PolyLog[n, z]`. -/
noncomputable def polyLog : HeadSem where
  sym := ⟨"rubi1", "PolyLog"⟩
  real := some (.point (fun xs => match xs with | [s, z] => realPolyLog s z | _ => 0)
    (fun xs => match xs with | [_, z] => z < 1 | _ => False))
  complex := some (.point (fun xs => match xs with | [s, z] => complexPolyLog s z | _ => 0)
    (fun xs => match xs with | [_, z] => z ∈ polyLogPlane | _ => False))

end OSR.Heads
