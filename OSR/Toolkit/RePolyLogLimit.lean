module

public import OSR.Heads.RePolyLog
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.Complex.Angle

@[expose] public section

/-!
# `re_polylog` is the real part of the polylogarithm on its branch cut

For real `z > 1` and `n = 2, 3, 4`, `Re (Li_n w)` tends to `rePolyLogValue n z` as `w → z` through the
non-real numbers, so from above and from below (`tendsto_re_complexPolyLog_two` and so on).  This follows
from the inversion formulas for `Li_n w` and `Li_n (1/w)` with `l = log (-w)`, off `[0, ∞)`:

* `Li_2 w + Li_2 (1/w) = -π²/6 - l²/2`
* `Li_3 w - Li_3 (1/w) = -π² l/6 - l³/6`
* `Li_4 w + Li_4 (1/w) = -7 π⁴/360 - π² l²/12 - l⁴/24`

Both sides have the same derivative, and at `w = -1` they agree by the values of `ζ(2)` and `ζ(4)`.
-/

namespace OSR.Toolkit

open OSR.Heads Filter Topology Complex

/-- A function with derivative `0` off `[0, ∞)` is constant there. -/
theorem eq_at_neg_one {f : ℂ → ℂ} (h : ∀ w, -w ∈ slitPlane → HasDerivAt f 0 w) {w : ℂ}
    (hw : -w ∈ slitPlane) : f w = f (-1) := by
  have h1 : ∀ u ∈ slitPlane, HasDerivAt (fun u => f (-u)) 0 u := fun u hu =>
    ((h (-u) (by simpa using hu)).comp u (hasDerivAt_neg u)).congr_deriv (by simp)
  have h2 := isOpen_slitPlane.is_const_of_deriv_eq_zero
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    (fun u hu => (h1 u hu).differentiableAt.differentiableWithinAt) (fun u hu => (h1 u hu).deriv) hw
    one_mem_slitPlane
  simpa using h2

theorem ne_zero_of_neg {w : ℂ} (hw : -w ∈ slitPlane) : w ≠ 0 :=
  neg_ne_zero.1 (slitPlane_ne_zero hw)

theorem mem_plane {w : ℂ} (hw : -w ∈ slitPlane) : w ∈ polyLogPlane := by
  rcases mem_slitPlane_iff.1 hw with h | h
  · exact .inr (by simp at h; linarith)
  · exact .inl (by simpa using h)

theorem inv_neg_mem {w : ℂ} (hw : -w ∈ slitPlane) : -w⁻¹ ∈ slitPlane := by
  rw [← inv_neg]
  exact inv_mem_slitPlane hw

theorem hasDerivAt_log_neg {w : ℂ} (hw : -w ∈ slitPlane) :
    HasDerivAt (fun v => log (-v)) w⁻¹ w :=
  ((hasDerivAt_log hw).comp w (hasDerivAt_neg w)).congr_deriv (by
    have := ne_zero_of_neg hw
    field_simp)

/-- The derivative of `Li_s (1/w)`. -/
theorem hasDerivAt_polyLog_inv (s : ℂ) {w : ℂ} (hw : -w ∈ slitPlane) :
    HasDerivAt (fun v => complexPolyLog s v⁻¹) (-(complexPolyLog (s - 1) w⁻¹ / w)) w := by
  have h0 := ne_zero_of_neg hw
  refine ((hasDerivAt_complexPolyLog s (mem_plane (inv_neg_mem hw)) (inv_ne_zero h0)).comp w
    (hasDerivAt_inv h0)).congr_deriv ?_
  field_simp

theorem inversion_one {w : ℂ} (hw : -w ∈ slitPlane) :
    complexPolyLog 1 w - complexPolyLog 1 w⁻¹ = -log (-w) := by
  have h := eq_at_neg_one (f := fun w => complexPolyLog 1 w - complexPolyLog 1 w⁻¹ + log (-w))
    (fun w hw => ?_) hw
  · simp at h
    linear_combination h
  · have h0 := ne_zero_of_neg hw
    have h1 : 1 - w ≠ 0 := fun h => by
      have := mem_plane hw
      rw [← sub_eq_zero.1 h] at this
      simp [polyLogPlane] at this
    refine (((hasDerivAt_complexPolyLog 1 (mem_plane hw) h0).fun_sub
      (hasDerivAt_polyLog_inv 1 hw)).fun_add (hasDerivAt_log_neg hw)).congr_deriv ?_
    rw [sub_self, complexPolyLog_zero_left (mem_plane hw),
      complexPolyLog_zero_left (mem_plane (inv_neg_mem hw))]
    have h2 : 1 - w⁻¹ ≠ 0 := by
      rw [show 1 - w⁻¹ = -((1 - w) * w⁻¹) by field_simp; ring]
      exact neg_ne_zero.2 (mul_ne_zero h1 (inv_ne_zero h0))
    have h3 : w - 1 ≠ 0 := fun h => h1 (by linear_combination -h)
    field_simp
    ring

/-- The alternating sum at `-1`, from the sum `Z` of `1/n^k`. -/
theorem complexPolyLog_neg_one {k : ℕ} (hk : 2 ≤ k) {Z : ℝ}
    (hZ : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k) Z) :
    complexPolyLog k (-1) = ((2 / 2 ^ k - 1) * Z : ℝ) := by
  -- The series is continuous on the closed disk.
  have hc : ContinuousOn (fun z : ℂ => ∑' n : ℕ, z ^ (n + 1) / ((n : ℂ) + 1) ^ (k : ℂ))
      (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (u := fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ k)
      (fun n => (continuousOn_pow _).div_const _)
      ((summable_nat_add_iff 1).2 hZ.summable) fun n z hz => ?_
    rw [cpow_natCast, norm_div, norm_pow, norm_pow]
    have h1 : ‖(n : ℂ) + 1‖ = ((n + 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_succ, norm_natCast]
    rw [h1]
    gcongr
    exact pow_le_one₀ (norm_nonneg _) (by simpa using hz)
  have hm : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hcl : (-1 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rwa [closure_ball _ one_ne_zero]
  have : (𝓝[Metric.ball (0 : ℂ) 1] (-1)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have l1 := (hc _ hm).mono_left (nhdsWithin_mono _ Metric.ball_subset_closedBall)
  have l2 : Tendsto (complexPolyLog k) (𝓝[Metric.ball (0 : ℂ) 1] (-1)) (𝓝 (complexPolyLog k (-1))) :=
    (differentiableAt_complexPolyLog k (.inr (by norm_num))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have e1 := tendsto_nhds_unique (l1.congr' ?_) l2
  swap
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hasSum_complexPolyLog k (by simpa using hz)).tsum_eq
  -- The even terms twice, minus all terms.
  have h2 : HasSum (fun n : ℕ => if Even n then 2 * ((1 : ℝ) / (n : ℝ) ^ k) else 0) (2 / 2 ^ k * Z) := by
    refine ((mul_right_injective₀ (two_ne_zero (α := ℕ))).hasSum_iff fun n hn => ?_).1 ?_
    · refine if_neg fun h => hn ?_
      obtain ⟨m, rfl⟩ := h
      exact ⟨m, by simp [two_mul]⟩
    · refine (hZ.mul_left (2 / 2 ^ k)).congr_fun fun n => ?_
      simp only [Function.comp_apply, even_two_mul, if_true]
      push_cast
      rw [mul_pow]
      field_simp
  have h3 := h2.sub hZ
  have h4 := (hasSum_nat_add_iff' (f := fun n : ℕ => (if Even n then 2 * ((1 : ℝ) / (n : ℝ) ^ k) else 0) -
    1 / (n : ℝ) ^ k) 1).2 h3
  have h5 := h4.mapL ofRealCLM
  rw [← e1]
  have h6 : HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) ^ (k : ℂ))
      (ofRealCLM (2 / 2 ^ k * Z - Z - ∑ n ∈ Finset.range 1,
        ((if Even n then 2 * ((1 : ℝ) / (n : ℝ) ^ k) else 0) - 1 / (n : ℝ) ^ k))) := by
    refine h5.congr_fun fun n => ?_
    have hn : ((n : ℂ) + 1) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast n.succ_ne_zero)
    rw [cpow_natCast]
    rcases Nat.even_or_odd (n + 1) with h | h
    · simp [h, h.neg_one_pow]
      field_simp
      ring
    · simp [Nat.not_even_iff_odd.2 h, h.neg_one_pow]
      field_simp
  have h7 : k ≠ 0 := by omega
  refine h6.tsum_eq.trans ?_
  simp [h7]
  ring

theorem inversion_two {w : ℂ} (hw : -w ∈ slitPlane) :
    complexPolyLog 2 w + complexPolyLog 2 w⁻¹ = -Real.pi ^ 2 / 6 - log (-w) ^ 2 / 2 := by
  have h := eq_at_neg_one (f := fun w => complexPolyLog 2 w + complexPolyLog 2 w⁻¹ + log (-w) ^ 2 / 2)
    (fun w hw => ?_) hw
  · have h1 := complexPolyLog_neg_one le_rfl hasSum_zeta_two
    norm_num at h h1
    rw [h1] at h
    push_cast at h
    linear_combination h
  · have h0 := ne_zero_of_neg hw
    refine (((hasDerivAt_complexPolyLog 2 (mem_plane hw) h0).fun_add
      (hasDerivAt_polyLog_inv 2 hw)).fun_add
        (((hasDerivAt_log_neg hw).fun_pow 2).div_const 2)).congr_deriv ?_
    rw [show (2 : ℂ) - 1 = 1 by norm_num]
    push_cast
    linear_combination w⁻¹ * inversion_one hw

theorem inversion_three {w : ℂ} (hw : -w ∈ slitPlane) :
    complexPolyLog 3 w - complexPolyLog 3 w⁻¹ =
      -(Real.pi ^ 2 / 6 * log (-w)) - log (-w) ^ 3 / 6 := by
  have h := eq_at_neg_one (f := fun w => complexPolyLog 3 w - complexPolyLog 3 w⁻¹ +
    Real.pi ^ 2 / 6 * log (-w) + log (-w) ^ 3 / 6) (fun w hw => ?_) hw
  · norm_num at h
    linear_combination h
  · have h0 := ne_zero_of_neg hw
    have hl := hasDerivAt_log_neg hw
    refine ((((hasDerivAt_complexPolyLog 3 (mem_plane hw) h0).fun_sub
      (hasDerivAt_polyLog_inv 3 hw)).fun_add (hl.const_mul (Real.pi ^ 2 / 6 : ℂ))).fun_add
        ((hl.fun_pow 3).div_const 6)).congr_deriv ?_
    rw [show (3 : ℂ) - 1 = 2 by norm_num]
    push_cast
    linear_combination w⁻¹ * inversion_two hw

theorem inversion_four {w : ℂ} (hw : -w ∈ slitPlane) :
    complexPolyLog 4 w + complexPolyLog 4 w⁻¹ =
      -(7 * Real.pi ^ 4 / 360) - Real.pi ^ 2 / 12 * log (-w) ^ 2 - log (-w) ^ 4 / 24 := by
  have h := eq_at_neg_one (f := fun w => complexPolyLog 4 w + complexPolyLog 4 w⁻¹ +
    Real.pi ^ 2 / 12 * log (-w) ^ 2 + log (-w) ^ 4 / 24) (fun w hw => ?_) hw
  · have h1 := complexPolyLog_neg_one (by norm_num) hasSum_zeta_four
    norm_num at h h1
    rw [h1] at h
    push_cast at h
    linear_combination h
  · have h0 := ne_zero_of_neg hw
    have hl := hasDerivAt_log_neg hw
    refine ((((hasDerivAt_complexPolyLog 4 (mem_plane hw) h0).fun_add
      (hasDerivAt_polyLog_inv 4 hw)).fun_add ((hl.fun_pow 2).const_mul (Real.pi ^ 2 / 12 : ℂ))).fun_add
        ((hl.fun_pow 4).div_const 24)).congr_deriv ?_
    rw [show (4 : ℂ) - 1 = 3 by norm_num]
    push_cast
    linear_combination w⁻¹ * inversion_three hw

section Limit

variable {z : ℝ}

/-- `log (-w) = p + i q` with `p → ln z` and `q² → π²`, from both sides of the cut. -/
theorem tendsto_log_neg (hz : 1 < z) :
    Tendsto (fun w : ℂ => (log (-w)).re) (𝓝 (z : ℂ)) (𝓝 (Real.log z)) ∧
      Tendsto (fun w : ℂ => (log (-w)).im ^ 2) (𝓝 (z : ℂ)) (𝓝 (Real.pi ^ 2)) := by
  have h0 : (z : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  constructor
  · have h1 : ContinuousAt (fun w : ℂ => Real.log ‖-w‖) (z : ℂ) :=
      continuousAt_id.neg.norm.log (by simpa using h0)
    have h2 := h1.tendsto
    simp only [norm_neg, norm_real, Real.norm_eq_abs, Real.log_abs] at h2
    simpa [log_re] using h2
  · have h1 : ContinuousAt (fun w : ℂ => InnerProductGeometry.angle (1 : ℂ) (-w)) (z : ℂ) :=
      ContinuousAt.comp (f := fun w : ℂ => ((1 : ℂ), -w)) (g := fun y : ℂ × ℂ =>
        InnerProductGeometry.angle y.1 y.2)
        (InnerProductGeometry.continuousAt_angle one_ne_zero (by simpa using h0)) (by fun_prop)
    have h2 := (h1.pow 2).tendsto
    have h3 : ∀ w : ℂ, w ≠ 0 → InnerProductGeometry.angle (1 : ℂ) (-w) ^ 2 = (log (-w)).im ^ 2 :=
      fun w hw => by rw [angle_one_left (neg_ne_zero.2 hw), sq_abs, log_im]
    have h4 : (log (-(z : ℂ))).im ^ 2 = Real.pi ^ 2 := by
      rw [log_im, ← ofReal_neg, arg_ofReal_of_neg (by linarith)]
    simp only [Pi.pow_apply] at h2
    rw [h3 _ h0, h4] at h2
    refine h2.congr' ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw
    exact h3 w hw

/-- `Li_n (1/w)` is continuous at `z > 1`. -/
theorem tendsto_polyLog_inv (hz : 1 < z) (n : ℝ) :
    Tendsto (fun w : ℂ => (complexPolyLog n w⁻¹).re) (𝓝 (z : ℂ)) (𝓝 (realPolyLog n z⁻¹)) := by
  have h0 : (z : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have h1 : ((z : ℂ))⁻¹ ∈ polyLogPlane := by
    rw [← ofReal_inv]
    exact ofReal_mem_polyLogPlane.2 (inv_lt_one_of_one_lt₀ hz)
  have h2 := (continuous_re.continuousAt.comp (ContinuousAt.comp (x := (z : ℂ))
    (g := complexPolyLog n) (f := fun w : ℂ => w⁻¹)
      (differentiableAt_complexPolyLog n h1).continuousAt (continuousAt_inv₀ h0))).tendsto
  simpa [realPolyLog, Function.comp_def] using h2

theorem neg_mem_of_im {w : ℂ} (hw : w.im ≠ 0) : -w ∈ slitPlane :=
  mem_slitPlane_iff.2 (.inr (by simpa using hw))

/-- **Order 2.** -/
theorem tendsto_re_complexPolyLog_two (hz : 1 < z) :
    Tendsto (fun w : ℂ => (complexPolyLog 2 w).re) (𝓝[{w | w.im ≠ 0}] (z : ℂ))
      (𝓝 (rePolyLogValue 2 z)) := by
  obtain ⟨h1, h2⟩ := tendsto_log_neg hz
  have h3 := tendsto_polyLog_inv hz 2
  have h4 := ((h3.neg.sub_const (Real.pi ^ 2 / 6)).sub (((h1.pow 2).sub h2).div_const 2)).mono_left
    (nhdsWithin_le_nhds (s := {w : ℂ | w.im ≠ 0}))
  rw [rePolyLogValue_two hz]
  convert h4.congr' ?_ using 2
  · ring
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have h5 := congr_arg re (eq_sub_of_add_eq (inversion_two (neg_mem_of_im hw)))
    generalize log (-w) = l at *
    rw [h5]
    simp [← ofReal_pow, pow_two]
    ring

/-- **Order 3.** -/
theorem tendsto_re_complexPolyLog_three (hz : 1 < z) :
    Tendsto (fun w : ℂ => (complexPolyLog 3 w).re) (𝓝[{w | w.im ≠ 0}] (z : ℂ))
      (𝓝 (rePolyLogValue 3 z)) := by
  obtain ⟨h1, h2⟩ := tendsto_log_neg hz
  have h3 := tendsto_polyLog_inv hz 3
  have h4 := ((h3.sub (h1.const_mul (Real.pi ^ 2 / 6))).sub
    (((h1.pow 3).sub ((h1.mul h2).const_mul 3)).div_const 6)).mono_left
      (nhdsWithin_le_nhds (s := {w : ℂ | w.im ≠ 0}))
  rw [rePolyLogValue_three hz]
  convert h4.congr' ?_ using 2
  · ring
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have h5 := congr_arg re (sub_eq_iff_eq_add.1 (inversion_three (neg_mem_of_im hw)))
    generalize log (-w) = l at *
    rw [h5]
    simp [← ofReal_pow, pow_succ]
    ring

/-- **Order 4.** -/
theorem tendsto_re_complexPolyLog_four (hz : 1 < z) :
    Tendsto (fun w : ℂ => (complexPolyLog 4 w).re) (𝓝[{w | w.im ≠ 0}] (z : ℂ))
      (𝓝 (rePolyLogValue 4 z)) := by
  obtain ⟨h1, h2⟩ := tendsto_log_neg hz
  have h3 := tendsto_polyLog_inv hz 4
  have h4 := (((h3.neg.sub_const (7 * Real.pi ^ 4 / 360)).sub
    (((h1.pow 2).sub h2).const_mul (Real.pi ^ 2 / 12))).sub
      ((((h1.pow 4).sub (((h1.pow 2).mul h2).const_mul 6)).add (h2.pow 2)).div_const 24)).mono_left
        (nhdsWithin_le_nhds (s := {w : ℂ | w.im ≠ 0}))
  rw [rePolyLogValue_four hz]
  convert h4.congr' ?_ using 2
  · ring
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have h5 := congr_arg re (eq_sub_of_add_eq (inversion_four (neg_mem_of_im hw)))
    generalize log (-w) = l at *
    rw [h5]
    simp [← ofReal_pow, pow_succ]
    ring

end Limit

end OSR.Toolkit
