module

public import OSR.Toolkit.PowerSplit

@[expose] public section

/-!
# Powers of products over ℂ, by the signs of the imaginary parts

`(u v) ^ p = u ^ p v ^ p` holds if the arguments of `u` and `v` add up to a number in `(-π, π]`.

* `split_opposite`: the product `(d + e x) (a / d + c x / e)` for real `a > 0`, `d > 0`, `e`, and
  `c < 0`;
* `quotient_cpow`: the quotient `k (z - r) / z` for real `k ≠ 0` and `r > 0`.
-/

namespace OSR.Toolkit

/-- `(u v) ^ p = u ^ p v ^ p` if the imaginary parts of `u` and `v` have opposite signs. -/
theorem cpow_mul_of_im {u v : ℂ} (p : ℂ) (hu : u ∈ Complex.slitPlane) (hv : v ∈ Complex.slitPlane)
    (h : 0 ≤ u.im ∧ v.im ≤ 0 ∨ u.im ≤ 0 ∧ 0 ≤ v.im) : (u * v) ^ p = u ^ p * v ^ p := by
  have key : ∀ u v : ℂ, v ∈ Complex.slitPlane → 0 ≤ u.im → v.im ≤ 0 →
      u.arg + v.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    intro u v hv h1 h2
    have a1 := Complex.arg_nonneg_iff.2 h1
    have a2 := Complex.neg_pi_lt_arg v
    have a3 := Complex.arg_le_pi u
    have a4 : v.arg ≤ 0 := by
      rcases h2.lt_or_eq with h2 | h2
      · exact (Complex.arg_neg_iff.2 h2).le
      · refine (Complex.arg_eq_zero_iff.2 ⟨?_, h2⟩).le
        exact (hv.resolve_right fun h => h h2).le
    constructor <;> linarith
  refine Complex.mul_cpow ?_ p
  rcases h with h | h
  · exact key _ _ hv h.1 h.2
  · rw [add_comm]; exact key _ _ hu h.2 h.1

/-- `(d + e x) (a / d + c x / e)` for real `a > 0`, `d > 0`, `e`, and `c < 0`. -/
theorem split_opposite {a c d e : ℝ} (ha : 0 < a) (hc : c < 0) (hd : 0 < d) (he : e ≠ 0) (x p : ℂ)
    (h : ((d + e * x) * (a * (d : ℂ)⁻¹ + c * (e : ℂ)⁻¹ * x)) ∈ Complex.slitPlane) :
    (d + e * x) ∈ Complex.slitPlane ∧ (a * (d : ℂ)⁻¹ + c * (e : ℂ)⁻¹ * x) ∈ Complex.slitPlane ∧
      ((d + e * x) * (a * (d : ℂ)⁻¹ + c * (e : ℂ)⁻¹ * x)) ^ p =
        (d + e * x) ^ p * (a * (d : ℂ)⁻¹ + c * (e : ℂ)⁻¹ * x) ^ p := by
  have r1 : ((d : ℂ) + e * x).re = d + e * x.re := by simp
  have i1 : ((d : ℂ) + e * x).im = e * x.im := by simp
  have ev : (a * (d : ℂ)⁻¹ + c * (e : ℂ)⁻¹ * x) = ((a * d⁻¹ : ℝ) : ℂ) + ((c * e⁻¹ : ℝ) : ℂ) * x := by
    push_cast; ring
  have r2 : (a * (d : ℂ)⁻¹ + c * (e : ℂ)⁻¹ * x).re = a * d⁻¹ + c * e⁻¹ * x.re := by
    rw [ev, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  have i2 : (a * (d : ℂ)⁻¹ + c * (e : ℂ)⁻¹ * x).im = c * e⁻¹ * x.im := by
    rw [ev, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, zero_add]
  generalize (d : ℂ) + e * x = u at *
  generalize a * (d : ℂ)⁻¹ + c * (e : ℂ)⁻¹ * x = v at *
  have hr : c * e⁻¹ = c * (e ^ 2)⁻¹ * e := by field_simp
  have hr0 : c * (e ^ 2)⁻¹ < 0 := mul_neg_of_neg_of_pos hc (by positivity)
  rw [hr] at r2 i2
  generalize c * (e ^ 2)⁻¹ = r at *
  have hq : 0 < a * d⁻¹ := by positivity
  have i3 : v.im = r * u.im := by rw [i2, i1]; ring
  have hs : u ∈ Complex.slitPlane ∧ v ∈ Complex.slitPlane := by
    by_cases hi : u.im = 0
    · have hv : v.im = 0 := by rw [i3, hi, mul_zero]
      have hp : 0 < u.re * v.re := by
        rcases h with h | h
        · simpa [hi, hv] using h
        · simp [hi, hv] at h
      have hu : 0 < u.re := by
        by_contra hu
        have hu : u.re ≤ 0 := not_lt.1 hu
        have h4 : r * (e * x.re) > 0 := mul_pos_of_neg_of_neg hr0 (by linarith)
        have h5 : 0 < v.re := by rw [r2]; linarith [mul_assoc r e x.re]
        exact absurd hp (mul_nonpos_of_nonpos_of_nonneg hu h5.le).not_gt
      exact ⟨.inl hu, .inl ((pos_iff_pos_of_mul_pos hp).1 hu)⟩
    · exact ⟨.inr hi, .inr (by rw [i3]; exact mul_ne_zero hr0.ne hi)⟩
  refine ⟨hs.1, hs.2, cpow_mul_of_im p hs.1 hs.2 ?_⟩
  rw [i3]
  rcases le_total 0 u.im with h | h
  · exact .inl ⟨h, mul_nonpos_of_nonpos_of_nonneg hr0.le h⟩
  · exact .inr ⟨h, mul_nonneg_of_nonpos_of_nonpos hr0.le h⟩

/-- `(u v) ^ p = u ^ p v ^ p` if `u`, `v`, and `u v` are in the same closed half plane. -/
theorem cpow_mul_of_same {u v : ℂ} (p : ℂ) (hu : u ∈ Complex.slitPlane) (hv : v ∈ Complex.slitPlane)
    (huv : u * v ∈ Complex.slitPlane)
    (h : 0 ≤ u.im ∧ 0 ≤ v.im ∧ 0 ≤ (u * v).im ∨ u.im ≤ 0 ∧ v.im ≤ 0 ∧ (u * v).im ≤ 0) :
    (u * v) ^ p = u ^ p * v ^ p := by
  have hu0 := Complex.slitPlane_ne_zero hu
  have hv0 := Complex.slitPlane_ne_zero hv
  have ku := norm_pos_iff.2 hu0
  have kv := norm_pos_iff.2 hv0
  have hs : (u * v).im = ‖u‖ * ‖v‖ * Real.sin (u.arg + v.arg) := by
    rw [Real.sin_add, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hu0, Complex.cos_arg hv0,
      Complex.mul_im]
    field_simp
    ring
  have k := mul_pos ku kv
  have a1 := Complex.arg_lt_pi_iff.2 (hu.imp le_of_lt id)
  have a2 := Complex.arg_lt_pi_iff.2 (hv.imp le_of_lt id)
  have a3 := Complex.neg_pi_lt_arg u
  have a4 := Complex.neg_pi_lt_arg v
  refine Complex.mul_cpow ?_ p
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have b1 := Complex.arg_nonneg_iff.2 h1
    have b2 := Complex.arg_nonneg_iff.2 h2
    refine ⟨by linarith [Real.pi_pos], not_lt.1 fun h4 => ?_⟩
    have h5 := Real.sin_neg_of_neg_of_neg_pi_lt (x := u.arg + v.arg - 2 * Real.pi) (by linarith)
      (by linarith)
    rw [Real.sin_sub_two_pi] at h5
    rw [hs] at h3
    exact absurd h3 (mul_neg_of_pos_of_neg k h5).not_ge
  · have b1 : u.arg ≤ 0 := h1.lt_or_eq.elim (fun h => (Complex.arg_neg_iff.2 h).le) fun h =>
      (Complex.arg_eq_zero_iff.2 ⟨(hu.resolve_right fun h' => h' h).le, h⟩).le
    have b2 : v.arg ≤ 0 := h2.lt_or_eq.elim (fun h => (Complex.arg_neg_iff.2 h).le) fun h =>
      (Complex.arg_eq_zero_iff.2 ⟨(hv.resolve_right fun h' => h' h).le, h⟩).le
    refine ⟨not_le.1 fun h4 => ?_, by linarith [Real.pi_pos]⟩
    rcases h4.lt_or_eq with h4 | h4
    · have h5 := Real.sin_pos_of_pos_of_lt_pi (x := u.arg + v.arg + 2 * Real.pi) (by linarith)
        (by linarith)
      rw [Real.sin_add_two_pi] at h5
      rw [hs] at h3
      exact absurd h3 (mul_pos k h5).not_ge
    · have h6 : (u * v).re = -(‖u‖ * ‖v‖) := by
        have : (u * v).re = ‖u‖ * ‖v‖ * Real.cos (u.arg + v.arg) := by
          rw [Real.cos_add, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hu0,
            Complex.cos_arg hv0, Complex.mul_re]
          field_simp
        rw [this, h4, Real.cos_neg, Real.cos_pi]; ring
      have h7 : (u * v).im = 0 := by rw [hs, h4, Real.sin_neg, Real.sin_pi]; ring
      rcases huv with h8 | h8
      · linarith
      · exact h8 h7

/-- `(k (z - r) / z) ^ p = (k (z - r)) ^ p / z ^ p` for real `k ≠ 0` and `r > 0`, off the cut. -/
theorem quotient_cpow {k r : ℝ} (hk : k ≠ 0) (hr : 0 < r) {z : ℂ} (p : ℂ)
    (hz : z ∈ Complex.slitPlane) (h : k * (z - r) * z⁻¹ ∈ Complex.slitPlane) :
    k * (z - r) ∈ Complex.slitPlane ∧
      (k * (z - r) * z⁻¹) ^ p = (k * (z - r)) ^ p * (z ^ p)⁻¹ := by
  have z0 := Complex.slitPlane_ne_zero hz
  have n0 := Complex.normSq_pos.2 z0
  have i1 : (k * (z - r) : ℂ).im = k * z.im := by
    rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have r1 : (k * (z - r) : ℂ).re = k * (z.re - r) := by
    rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  have i2 : (z⁻¹).im = -z.im / Complex.normSq z := Complex.inv_im z
  have hi : z⁻¹ ∈ Complex.slitPlane := by
    rcases hz with hz | hz
    · exact .inl (by rw [Complex.inv_re]; exact div_pos hz n0)
    · exact .inr (by rw [i2]; exact div_ne_zero (neg_ne_zero.2 hz) n0.ne')
  have i3 : (k * (z - r) * z⁻¹ : ℂ).im = k * r * z.im / Complex.normSq z := by
    rw [Complex.mul_im, i1, r1, Complex.inv_re, i2]
    field_simp
    ring
  have hN : (k * (z - r) : ℂ) ∈ Complex.slitPlane := by
    by_cases h0 : z.im = 0
    · have hz : 0 < z.re := hz.resolve_right fun h => h h0
      have h1 := h.resolve_right fun h => h (by rw [i3, h0]; simp)
      rw [Complex.mul_re, i1, h0, mul_zero, zero_mul, sub_zero, Complex.inv_re] at h1
      exact .inl ((pos_iff_pos_of_mul_pos h1).2 (div_pos hz n0))
    · exact .inr (by rw [i1]; exact mul_ne_zero hk h0)
  have e : (z⁻¹) ^ p = (z ^ p)⁻¹ := Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hz).1
  refine ⟨hN, ?_⟩
  rw [← e]
  rcases lt_or_gt_of_ne hk with hk | hk
  · refine cpow_mul_of_same p hN hi h ?_
    rw [i1, i2, i3]
    rcases le_total 0 z.im with h | h
    · exact .inr ⟨mul_nonpos_of_nonpos_of_nonneg hk.le h,
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h) n0.le,
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hk.le hr.le) h) n0.le⟩
    · exact .inl ⟨mul_nonneg_of_nonpos_of_nonpos hk.le h, div_nonneg (neg_nonneg.2 h) n0.le,
        div_nonneg (mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg hk.le hr.le) h) n0.le⟩
  · refine cpow_mul_of_im p hN hi ?_
    rw [i1, i2]
    rcases le_total 0 z.im with h | h
    · exact .inl ⟨mul_nonneg hk.le h, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h) n0.le⟩
    · exact .inr ⟨mul_nonpos_of_nonneg_of_nonpos hk.le h, div_nonneg (neg_nonneg.2 h) n0.le⟩

end OSR.Toolkit
