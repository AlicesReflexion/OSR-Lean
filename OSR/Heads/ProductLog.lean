module

public import OSR.HeadSemantics
public import OSR.ThirdParty.LeanDLMF.LambertWConstruction
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# `ProductLog`

`W z`, the principal solution of `W e^W = z` (Lambert's W function).

Domain.  Over ℝ, `W x` is defined for `x > -1/e`, and is the solution `≥ -1`.
Over ℂ it is defined off the branch cut `(-∞, -1/e]`; there `W` is the inverse of
`w ↦ w e^w` on the region around the real half-line `(-1, ∞)`.  Both domains leave
out the branch point `-1/e`, where `W = -1` but `W` has no derivative, and the
complex one leaves out the cut, where Mathematica takes the limit from above.  So
the function has a derivative wherever it is defined.  `complexProductLog_ofReal`
says that the complex function extends the real one.

Convention: Mathematica's `ProductLog[z]`.  Checked numerically with Wolfram
Engine 15.0: `ProductLog[z]` agrees with the definition, that is, it solves
`w e^w = z` with `|Im (w + log w)| < π`, or is real and `≥ -1`, at
`z = 0.7, 5, -0.2, -0.36, 1.2+0.8i, -3+0.5i, -3-0.5i, -0.5-0.01i, 40i`.
The two-argument form `ProductLog[k, z]` has no meaning here.
-/

namespace OSR.Heads

open OSR.ThirdParty.LeanDLMF

/-! ### Over ℝ -/

/-- The real product logarithm: the solution `y ≥ -1` of `y e^y = x`. -/
noncomputable def realProductLog (x : ℝ) : ℝ := lambertRealUpper x

theorem realProductLog_spec {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    -1 ≤ realProductLog x ∧ realProductLog x * Real.exp (realProductLog x) = x :=
  lambertRealUpper_spec hx

theorem realProductLog_mul_exp {x : ℝ} (hx : -Real.exp (-1) < x) :
    realProductLog x * Real.exp (realProductLog x) = x := (realProductLog_spec hx.le).2

theorem neg_one_lt_realProductLog {x : ℝ} (hx : -Real.exp (-1) < x) :
    -1 < realProductLog x := by
  refine lt_of_le_of_ne (realProductLog_spec hx.le).1 fun h => hx.ne ?_
  rw [← realProductLog_mul_exp hx, ← h]
  ring

theorem hasDerivAt_realProductLog {x : ℝ} (hx : -Real.exp (-1) < x) :
    HasDerivAt realProductLog
      (1 / (Real.exp (realProductLog x) * (1 + realProductLog x))) x := by
  set w := realProductLog x with hw
  have hw1 : -1 < w := neg_one_lt_realProductLog hx
  have hf : HasDerivAt (fun y : ℝ => y * Real.exp y) (Real.exp w * (1 + w)) w :=
    ((hasDerivAt_id w).mul (Real.hasDerivAt_exp w)).congr_deriv (by simp only [id]; ring)
  have hc : ContinuousAt realProductLog x := by
    -- `W` is monotone with an open image, being the inverse of a strictly monotone function
    have hmono : StrictMonoOn realProductLog (Set.Ioi (-Real.exp (-1))) := fun a ha b hb hab => by
      by_contra hle
      have := strictMonoOn_mul_exp_Ici.monotoneOn (realProductLog_spec (le_of_lt hb)).1
        (realProductLog_spec (le_of_lt ha)).1 (not_lt.1 hle)
      simp only [realProductLog_mul_exp ha, realProductLog_mul_exp hb] at this
      exact absurd hab (not_lt.2 this)
    refine hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hx) ?_
    filter_upwards [Ioi_mem_nhds hw1] with y hy
    have hy' : -Real.exp (-1) < y * Real.exp y := by
      have := strictMonoOn_mul_exp_Ici (Set.self_mem_Ici) (Set.mem_Ici.2 (le_of_lt hy)) hy
      simpa using this
    exact ⟨y * Real.exp y, hy', strictMonoOn_mul_exp_Ici.injOn (realProductLog_spec hy'.le).1
      (Set.mem_Ici.2 (le_of_lt hy)) (realProductLog_mul_exp hy')⟩
  rw [one_div]
  exact hf.of_local_left_inverse hc
    (mul_ne_zero (Real.exp_pos _).ne' (by linarith))
    (Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy => realProductLog_mul_exp hy)

/-- `W (y e^y) = y` for `y > -1`. -/
theorem realProductLog_eq {y : ℝ} (hy : -1 < y) : realProductLog (y * Real.exp y) = y := by
  have h : -Real.exp (-1) < y * Real.exp y := by
    simpa using strictMonoOn_mul_exp_Ici Set.self_mem_Ici (Set.mem_Ici.2 hy.le) hy
  exact strictMonoOn_mul_exp_Ici.injOn (realProductLog_spec h.le).1 (Set.mem_Ici.2 hy.le)
    (realProductLog_mul_exp h)

/-! ### Over ℂ -/

/-- The complex plane without the branch cut `(-∞, -1/e]` of the product logarithm. -/
def productLogPlane : Set ℂ := {z | -Real.exp (-1) < z.re ∨ z.im ≠ 0}

/-- The principal complex product logarithm. -/
noncomputable def complexProductLog (z : ℂ) : ℂ := lambertBranchValue 0 z

theorem complexProductLog_mul_exp (z : ℂ) :
    complexProductLog z * Complex.exp (complexProductLog z) = z :=
  lambertBranchValue_mul_exp 0 z (Or.inr rfl)

theorem one_add_complexProductLog_ne_zero {z : ℂ} (hz : z ∈ productLogPlane) :
    1 + complexProductLog z ≠ 0 := by
  intro h
  have hW : complexProductLog z = -1 := by linear_combination h
  have he := complexProductLog_mul_exp z
  rw [hW, show (-1 : ℂ) * Complex.exp (-1) = ((-Real.exp (-1) : ℝ) : ℂ) by push_cast; ring] at he
  rcases hz with hz | hz
  · rw [← he, Complex.ofReal_re] at hz
    exact lt_irrefl _ hz
  · exact hz (by rw [← he, Complex.ofReal_im])

theorem hasDerivAt_complexProductLog {z : ℂ} (hz : z ∈ productLogPlane) :
    HasDerivAt complexProductLog
      (1 / (Complex.exp (complexProductLog z) * (1 + complexProductLog z))) z := by
  set w := complexProductLog z with hw
  have hf : HasDerivAt (fun y : ℂ => y * Complex.exp y) (Complex.exp w * (1 + w)) w :=
    ((hasDerivAt_id w).mul (Complex.hasDerivAt_exp w)).congr_deriv (by simp only [id]; ring)
  rw [one_div]
  exact hf.of_local_left_inverse (differentiableAt_lambertBranchValue_zero hz).continuousAt
    (mul_ne_zero (Complex.exp_ne_zero _) (one_add_complexProductLog_ne_zero hz))
    (Filter.Eventually.of_forall complexProductLog_mul_exp)

/-- The complex function extends the real one. -/
theorem complexProductLog_ofReal {x : ℝ} (hx : -Real.exp (-1) < x) :
    complexProductLog x = realProductLog x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact (lambertBranchValue_zero_ofReal hx.le h).1
  · have h0 : realProductLog 0 = 0 := by simpa using realProductLog_mul_exp hx
    simp [complexProductLog, lambertBranchValue, h0]
  · have he := realProductLog_mul_exp hx
    have hw : 0 < realProductLog x := pos_of_mul_pos_left (by rwa [he]) (Real.exp_pos _).le
    have hs : ((realProductLog x : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hw)
    have hl : Complex.log x + 2 * Real.pi * Complex.I * (0 : ℤ)
        = lambertLogMap (realProductLog x : ℂ) := by
      rw [lambertLogMap, ← Complex.ofReal_log hw.le, ← Complex.ofReal_log h.le]
      have : Real.log x = realProductLog x + Real.log (realProductLog x) := by
        conv_lhs => rw [← he]
        rw [Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
      rw [this]; push_cast; ring
    rw [complexProductLog,
      lambertBranchValue_of_mem_slitPlane 0 (Or.inl (by simpa using h)), hl,
      lambertLogMapInv_lambertLogMap hs]

/-- RUBI's `ProductLog[z]`. -/
noncomputable def productLog : HeadSem where
  sym := ⟨"rubi1", "ProductLog"⟩
  real := some (.point (fun xs => match xs with | [z] => realProductLog z | _ => 0)
    (fun xs => match xs with | [z] => -Real.exp (-1) < z | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexProductLog z | _ => 0)
    (fun xs => match xs with | [z] => z ∈ productLogPlane | _ => False))

end OSR.Heads
