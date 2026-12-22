module

public import OSR.Interp
public import OSR.Toolkit.SegmentPrimitive
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Integrals in an amplitude

`ampIntegral h φ` is `∫_0^φ h(sin² θ) dθ` over ℂ along a fixed path, for a kernel `h` that is
holomorphic on an open set `R` which contains `t s` for each `s ∈ R` and `t ∈ [0, 1]`
(`AmpKernel h R`).  The incomplete elliptic integrals are the case `h(s) = (1 - m s)^(∓1/2)`.

The path.  Let `k π` be the multiple of `π` nearest to `Re φ`.  The path goes along the real axis
from `0` to `k π`, and from there to `φ` through the points `θ` with `sin θ = t sin φ`,
`0 ≤ t ≤ 1` (in the variable `w = sin θ` this is a segment).  Where `Re φ` is an odd multiple of
`π/2`, it goes along the real axis to `Re φ`, and then straight to `φ`.

`hasDerivAt_ampIntegral`: the derivative at `φ` is `h(sin² φ)` for every `φ` with `sin² φ ∈ R`.
So the function is holomorphic on all of this set, also across the lines on which `Re φ` is an
odd multiple of `π/2`, and it has a cut only where the integrand has one.  Along the real axis it
is the ordinary integral (`ampIntegral_ofReal`, `ampIntegral_ofReal_of_strip`).
-/

namespace OSR.Toolkit

open OSR.ThirdParty.LeanDLMF MeasureTheory Filter Topology Set

/-- A kernel holomorphic on an open set that is star-shaped about `0`. -/
structure AmpKernel (h : ℂ → ℂ) (R : Set ℂ) : Prop where
  isOpen : IsOpen R
  diff : DifferentiableOn ℂ h R
  radial : ∀ s ∈ R, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * s ∈ R

/-- `∫_0^x h(sin² θ) dθ` along the real axis. -/
noncomputable def ampReal (h : ℂ → ℂ) (x : ℝ) : ℂ := ∫ θ in (0 : ℝ)..x, h (Complex.sin θ ^ 2)

/-- The integral from `0` to `φ` for `|Re φ| < π/2`, as an integral in `w = sin θ`. -/
noncomputable def ampStrip (h : ℂ → ℂ) (φ : ℂ) : ℂ :=
  primitive (fun w => h (w ^ 2) * (FnC.sqrt (1 - w ^ 2))⁻¹) (Complex.sin φ)

open scoped Classical in
/-- `∫_0^φ h(sin² θ) dθ` along the path described above. -/
noncomputable def ampIntegral (h : ℂ → ℂ) (φ : ℂ) : ℂ :=
  if Real.cos φ.re = 0 then
    ampReal h φ.re + primitive (fun w => h (Complex.sin (φ.re + w) ^ 2)) (φ.im * Complex.I)
  else ampReal h (round (φ.re / Real.pi) * Real.pi) +
    ampStrip h (φ - round (φ.re / Real.pi) * Real.pi)

/-! ### Sines and strips -/

theorem cos_re_pos {φ : ℂ} (h : 0 < Real.cos φ.re) : 0 < (Complex.cos φ).re := by
  rw [Complex.cos_eq φ]
  have : (Complex.cos φ.re * Complex.cosh φ.im - Complex.sin φ.re * Complex.sinh φ.im
      * Complex.I).re = Real.cos φ.re * Real.cosh φ.im := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp [Complex.mul_re, Complex.cos_ofReal_re]
  rw [this]
  exact mul_pos h (Real.cosh_pos _)

theorem sq_mem_slitPlane {z : ℂ} (h : 0 < z.re) : z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : z.im = 0
  · left; simp [pow_two, hi]; exact h.ne'
  · right
    simp only [pow_two, Complex.mul_im]
    intro hc
    have : z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact h.ne' h'
    · exact hi h'

theorem sin_sub_int_mul_pi_sq (φ : ℂ) (k : ℤ) :
    Complex.sin (φ - k * Real.pi) ^ 2 = Complex.sin φ ^ 2 := by
  have hs : ∀ z : ℂ, Complex.sin z ^ 2 = (1 - Complex.cos (2 * z)) / 2 := fun z => by
    rw [Complex.cos_two_mul]; linear_combination Complex.sin_sq_add_cos_sq z
  rw [hs, hs, show 2 * (φ - k * Real.pi) = 2 * φ - k * (2 * Real.pi) by ring,
    Complex.cos_sub_int_mul_two_pi]

/-- `|x - k π| < π/2` says that `k π` is the nearest multiple of `π`. -/
theorem ampIntegral_eq_strip (h : ℂ → ℂ) {φ : ℂ} {k : ℤ} (hk : |φ.re - k * Real.pi| < Real.pi / 2) :
    ampIntegral h φ = ampReal h (k * Real.pi) + ampStrip h (φ - k * Real.pi) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hk
  have hr : round (φ.re / Real.pi) = k := by
    rw [round_eq_iff, mem_Ico, le_div_iff₀ hpi, div_lt_iff₀ hpi]
    constructor <;> linarith
  have hc : Real.cos φ.re ≠ 0 := by
    have := (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne'
    rw [Real.cos_sub_int_mul_pi] at this
    exact right_ne_zero_of_mul this
  rw [ampIntegral, ite_eq_right hc, hr]

theorem exists_strip {x : ℝ} (hc : Real.cos x ≠ 0) : ∃ k : ℤ, |x - k * Real.pi| < Real.pi / 2 := by
  have hpi := Real.pi_pos
  refine ⟨round (x / Real.pi), ?_⟩
  set k := round (x / Real.pi) with hk
  have h := round_eq_iff.1 hk.symm
  rw [mem_Ico, le_div_iff₀ hpi, div_lt_iff₀ hpi] at h
  refine abs_lt.2 ⟨lt_of_le_of_ne (by linarith [h.1]) fun he => hc ?_, by linarith [h.2]⟩
  have : Real.cos (x - k * Real.pi) = 0 := by rw [← he, Real.cos_neg, Real.cos_pi_div_two]
  rw [Real.cos_sub_int_mul_pi] at this
  exact (mul_eq_zero.1 this).resolve_left (zpow_ne_zero _ (by norm_num))

namespace AmpKernel

variable {h : ℂ → ℂ} {R : Set ℂ}

/-! ### Inside a strip -/

theorem hasDerivAt_strip (K : AmpKernel h R) {φ : ℂ} (hφ : |φ.re| < Real.pi / 2)
    (hR : Complex.sin φ ^ 2 ∈ R) : HasDerivAt (ampStrip h) (h (Complex.sin φ ^ 2)) φ := by
  have hc : 0 < (Complex.cos φ).re := cos_re_pos (Real.cos_pos_of_mem_Ioo (abs_lt.1 hφ))
  have hcs : 1 - Complex.sin φ ^ 2 = Complex.cos φ ^ 2 := by
    linear_combination -Complex.sin_sq_add_cos_sq φ
  set U : Set ℂ := {w | 1 - w ^ 2 ∈ Complex.slitPlane ∧ w ^ 2 ∈ R}
  have hU : IsOpen U := (Complex.isOpen_slitPlane.preimage (by fun_prop)).inter
    (K.isOpen.preimage (by fun_prop))
  have hf : DifferentiableOn ℂ (fun w => h (w ^ 2) * (FnC.sqrt (1 - w ^ 2))⁻¹) U := by
    rintro w ⟨h1, h2⟩
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul ?_ ?_)
    · exact DifferentiableAt.comp (g := h) (f := fun w => w ^ 2) w
        (K.diff.differentiableAt (K.isOpen.mem_nhds h2)) (by fun_prop)
    · refine DifferentiableAt.fun_inv (DifferentiableAt.cpow_const (f := fun w => 1 - w ^ 2)
        (by fun_prop) h1) ?_
      simp [FnC.sqrt, Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero h1]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * Complex.sin φ ∈ U := by
    intro t ht
    have ht2 : t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg t, pow_le_one₀ ht.1 ht.2⟩
    constructor
    · have := Complex.starConvex_one_slitPlane.add_smul_mem (y := -(Complex.sin φ ^ 2))
        (by rw [← sub_eq_add_neg, hcs]; exact sq_mem_slitPlane hc) ht2.1 ht2.2
      convert this using 1
      simp [Complex.real_smul]; ring
    · have := K.radial _ hR _ ht2
      rw [mul_pow]
      exact_mod_cast this
  have hp := (hasDerivAt_primitive_of_segment hU hf hseg).comp φ (Complex.hasDerivAt_sin φ)
  refine hp.congr_deriv ?_
  rw [hcs, FnC.sqrt, Complex.sq_cpow_two_inv hc, mul_assoc,
    inv_mul_cancel₀ (fun h0 => by simp [h0] at hc), mul_one]

theorem hasDerivAt_of_cos_ne (K : AmpKernel h R) {φ : ℂ} (hc : Real.cos φ.re ≠ 0)
    (hR : Complex.sin φ ^ 2 ∈ R) : HasDerivAt (ampIntegral h) (h (Complex.sin φ ^ 2)) φ := by
  obtain ⟨k, hk⟩ := exists_strip hc
  have hd := ((K.hasDerivAt_strip (φ := φ - k * Real.pi) (by simpa using hk)
    (by rwa [sin_sub_int_mul_pi_sq])).comp φ ((hasDerivAt_id φ).sub_const _)).const_add
      (ampReal h (k * Real.pi))
  rw [sin_sub_int_mul_pi_sq, mul_one] at hd
  refine hd.congr_of_eventuallyEq ?_
  have ho : IsOpen {v : ℂ | |v.re - k * Real.pi| < Real.pi / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  exact Filter.eventually_of_mem (ho.mem_nhds hk) fun v hv => ampIntegral_eq_strip h hv

/-! ### On the real axis -/

theorem mem_of_one (K : AmpKernel h R) (h1 : (1 : ℂ) ∈ R) (x : ℝ) : Complex.sin x ^ 2 ∈ R := by
  have := K.radial 1 h1 (Real.sin x ^ 2) ⟨sq_nonneg _, Real.sin_sq_le_one x⟩
  simpa using this

theorem continuousAt_kernel (K : AmpKernel h R) {x : ℝ} (hx : Complex.sin x ^ 2 ∈ R) :
    ContinuousAt (fun θ : ℝ => h (Complex.sin θ ^ 2)) x :=
  ContinuousAt.comp (g := h) (f := fun θ : ℝ => Complex.sin θ ^ 2)
    (K.diff.differentiableAt (K.isOpen.mem_nhds hx)).continuousAt (by fun_prop)

theorem ampStrip_ofReal (K : AmpKernel h R) {x : ℝ} (hx : |x| < Real.pi / 2)
    (hR : Complex.sin x ^ 2 ∈ R) : ampStrip h x = ampReal h x := by
  have hmem : ∀ θ ∈ uIcc 0 x, |θ| < Real.pi / 2 ∧ Complex.sin θ ^ 2 ∈ R := by
    intro θ hθ
    have hle : |θ| ≤ |x| := by simpa using abs_sub_left_of_mem_uIcc hθ
    refine ⟨hle.trans_lt hx, ?_⟩
    have hs : Real.sin θ ^ 2 ≤ Real.sin x ^ 2 := by
      have he : ∀ y : ℝ, Real.sin y ^ 2 = Real.sin |y| ^ 2 := fun y => by
        rcases abs_choice y with hy | hy <;> simp [hy]
      rw [he, he x]
      have h0 : 0 ≤ Real.sin |θ| :=
        Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      exact pow_le_pow_left₀ h0 (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [abs_nonneg θ, Real.pi_pos]) hx.le hle) 2
    rcases eq_or_ne (Real.sin x) 0 with h0 | h0
    · have : Real.sin θ = 0 := by nlinarith [sq_nonneg (Real.sin θ), h0]
      rw [← Complex.ofReal_sin] at hR ⊢
      rw [this]; rwa [h0] at hR
    · have hp : 0 < Real.sin x ^ 2 := by positivity
      have := K.radial _ hR (Real.sin θ ^ 2 / Real.sin x ^ 2)
        ⟨by positivity, (div_le_one hp).2 hs⟩
      rw [← Complex.ofReal_sin, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ hp.ne'] at this
      simpa using this
  have hd : ∀ θ ∈ uIcc 0 x, HasDerivAt (fun y : ℝ => ampStrip h y) (h (Complex.sin θ ^ 2)) θ :=
    fun θ hθ => (K.hasDerivAt_strip (φ := θ) (by simpa using (hmem θ hθ).1) (hmem θ hθ).2).comp_ofReal
  have hi : IntervalIntegrable (fun θ : ℝ => h (Complex.sin θ ^ 2)) volume 0 x :=
    ContinuousOn.intervalIntegrable fun θ hθ =>
      (K.continuousAt_kernel (hmem θ hθ).2).continuousWithinAt
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [ampReal, this]
  simp [ampStrip, primitive]

theorem ampReal_shift (K : AmpKernel h R) (h1 : (1 : ℂ) ∈ R) (k : ℤ) (x : ℝ) :
    ampReal h (k * Real.pi) + ampReal h (x - k * Real.pi) = ampReal h x := by
  have hc : Continuous fun θ : ℝ => h (Complex.sin θ ^ 2) :=
    continuous_iff_continuousAt.2 fun y => K.continuousAt_kernel (K.mem_of_one h1 y)
  have := intervalIntegral.integral_comp_sub_right (a := k * Real.pi) (b := x)
    (fun θ : ℝ => h (Complex.sin θ ^ 2)) (k * Real.pi)
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
    sin_sub_int_mul_pi_sq, sub_self] at this
  rw [ampReal, ampReal, ampReal, ← this]
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

/-- Where the kernel is holomorphic at `1`, the function is the integral along the real axis. -/
theorem ampIntegral_ofReal (K : AmpKernel h R) (h1 : (1 : ℂ) ∈ R) (x : ℝ) :
    ampIntegral h x = ampReal h x := by
  by_cases hc : Real.cos x = 0
  · simp [ampIntegral, hc, primitive]
  · obtain ⟨k, hk⟩ := exists_strip hc
    rw [ampIntegral_eq_strip h (φ := x) (by simpa using hk), ← K.ampReal_shift h1 k x]
    congr 1
    have := K.ampStrip_ofReal (x := x - k * Real.pi) hk (K.mem_of_one h1 _)
    simpa using this

theorem ampIntegral_ofReal_of_strip (K : AmpKernel h R) {x : ℝ} (hx : |x| < Real.pi / 2)
    (hR : Complex.sin x ^ 2 ∈ R) : ampIntegral h x = ampReal h x := by
  rw [ampIntegral_eq_strip h (φ := x) (k := 0) (by simpa using hx), ← K.ampStrip_ofReal hx hR]
  simp [ampReal]

/-! ### Across the lines between the strips -/

theorem hasDerivAt_of_cos_eq (K : AmpKernel h R) {φ : ℂ} (hc : Real.cos φ.re = 0)
    (hR : Complex.sin φ ^ 2 ∈ R) : HasDerivAt (ampIntegral h) (h (Complex.sin φ ^ 2)) φ := by
  set c : ℝ := φ.re with hcdef
  have hpi := Real.pi_pos
  -- on the line `Re = c` the value of `sin²` is `cosh²`
  have hline : ∀ y : ℝ, Complex.sin (c + y * Complex.I) ^ 2 = (Real.cosh y ^ 2 : ℝ) := by
    intro y
    have hs : Real.sin c ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq c]
    rw [Complex.sin_add_mul_I, ← Complex.ofReal_cos, hc]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_pow]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_pow, hs]
    push_cast; ring
  have hφ : φ = c + φ.im * Complex.I := (Complex.re_add_im φ).symm
  have hRy : ((Real.cosh φ.im ^ 2 : ℝ) : ℂ) ∈ R := by rw [← hline, ← hφ]; exact hR
  have hmem : ∀ y : ℝ, |y| ≤ |φ.im| → Complex.sin (c + y * Complex.I) ^ 2 ∈ R := by
    intro y hy
    have hle : Real.cosh y ^ 2 ≤ Real.cosh φ.im ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos y).le (Real.cosh_le_cosh.2 hy) 2
    have hp : 0 < Real.cosh φ.im ^ 2 := by positivity
    have := K.radial _ hRy (Real.cosh y ^ 2 / Real.cosh φ.im ^ 2)
      ⟨by positivity, (div_le_one hp).2 hle⟩
    rwa [← Complex.ofReal_mul, div_mul_cancel₀ _ hp.ne', ← hline] at this
  have h1 : (1 : ℂ) ∈ R := by
    have := hmem 0 (by simp)
    rw [hline] at this
    simpa using this
  -- an antiderivative `g` on a convex open neighbourhood `N` of the segment from `c` to `φ`
  set U : Set ℂ := {z | Complex.sin z ^ 2 ∈ R ∧ |z.re - c| < Real.pi}
  have hU : IsOpen U :=
    (K.isOpen.preimage (f := fun z => Complex.sin z ^ 2) (by fun_prop)).inter
      (isOpen_lt (f := fun z : ℂ => |z.re - c|) (by fun_prop) continuous_const)
  have hseg : segment ℝ (c : ℂ) φ ⊆ U := by
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    have he : (c : ℂ) + t • (φ - c) = c + (t * φ.im : ℝ) * Complex.I := by
      conv_lhs => rw [hφ]
      simp [Complex.real_smul]; ring
    beta_reduce
    rw [he]
    refine ⟨hmem _ ?_, by simpa using hpi⟩
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  obtain ⟨N, hNU, hNo, hNc, hcN, hφN⟩ := exists_convex_open_segment hU hseg
  have hfN : DifferentiableOn ℂ (fun z => h (Complex.sin z ^ 2)) N := fun z hz =>
    (DifferentiableAt.comp (g := h) (f := fun z => Complex.sin z ^ 2) z
      (K.diff.differentiableAt (K.isOpen.mem_nhds (hNU hz).1)) (by fun_prop)).differentiableWithinAt
  obtain ⟨g, hg⟩ := exists_hasDerivAt_of_convex hNo hNc hfN
  have hcA : Continuous fun θ : ℝ => h (Complex.sin θ ^ 2) :=
    continuous_iff_continuousAt.2 fun y => K.continuousAt_kernel (K.mem_of_one h1 y)
  have hAc : Tendsto (ampReal h) (𝓝 c) (𝓝 (ampReal h c)) :=
    (intervalIntegral.continuous_primitive (fun _ _ => hcA.intervalIntegrable _ _) 0).tendsto c
  have hgc : Tendsto (fun x : ℝ => g x) (𝓝 c) (𝓝 (g c)) :=
    ((hg _ hcN).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  have hcr : ∀ᶠ x : ℝ in 𝓝 c, (x : ℂ) ∈ N :=
    Complex.continuous_ofReal.continuousAt.eventually (hNo.mem_nhds hcN)
  -- on a side of the line the function is `g` plus a constant, found by going to `c`
  have side : ∀ S : Set ℂ, IsOpen S → Convex ℝ S → (∀ z ∈ N ∩ S, Real.cos z.re ≠ 0) →
      (∃ᶠ x : ℝ in 𝓝 c, (x : ℂ) ∈ S) →
      ∀ z ∈ N ∩ S, ampIntegral h z = g z + (ampReal h c - g c) := by
    intro S hSo hSc hS hfr z hz
    have hd : ∀ w ∈ N ∩ S, HasDerivAt (fun w => ampIntegral h w - g w) 0 w := fun w hw => by
      simpa using (K.hasDerivAt_of_cos_ne (hS w hw) (hNU hw.1).1).fun_sub (hg w hw.1)
    have hconst : ∀ w ∈ N ∩ S, ampIntegral h w - g w = ampIntegral h z - g z := fun w hw =>
      (hNc.inter hSc).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
        (fun v hv => by
          rw [(hd v hv).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            ((hNo.inter hSo).uniqueDiffOn v hv)]
          ext; simp) hw hz
    have hlim : Tendsto (fun x : ℝ => ampReal h x - g x) (𝓝 c) (𝓝 (ampReal h c - g c)) :=
      hAc.sub hgc
    have hfe : ∃ᶠ x : ℝ in 𝓝 c, ampReal h x - g x = ampIntegral h z - g z :=
      (hfr.and_eventually hcr).mono fun x hx => by
        rw [← hconst x ⟨hx.2, hx.1⟩, K.ampIntegral_ofReal h1]
    have := isClosed_singleton.mem_of_frequently_of_tendsto
      (hfe.mono fun x hx => (Set.mem_singleton_iff.2 hx)) hlim
    rw [Set.mem_singleton_iff] at this
    rw [this]; ring
  have hcos : ∀ z ∈ N, z.re ≠ c → Real.cos z.re ≠ 0 := by
    intro z hz hne h0
    obtain ⟨hz1, hz2⟩ := abs_lt.1 (hNU hz).2
    have hs : Real.sin (z.re - c) = 0 := by rw [Real.sin_sub, hc, h0]; ring
    exact hne (by linarith [(Real.sin_eq_zero_iff_of_lt_of_lt hz1 hz2).1 hs])
  have hall : ∀ z ∈ N, ampIntegral h z = g z + (ampReal h c - g c) := by
    intro z hz
    rcases lt_trichotomy z.re c with hlt | heq | hgt
    · refine side {z | z.re < c} (isOpen_lt (by fun_prop) continuous_const)
        (convex_halfSpace_re_lt c) (fun w hw => hcos w hw.1 (ne_of_lt hw.2)) ?_ z ⟨hz, hlt⟩
      exact (frequently_lt_nhds c).mono fun x hx => by simpa using hx
    · have hzc : z = c + z.im * Complex.I := by rw [← heq]; exact (Complex.re_add_im z).symm
      have hN' : Convex ℝ {w : ℂ | (c : ℂ) + w ∈ N} :=
        hNc.translate_preimage_right (c : ℂ)
      have hp := primitive_eq_sub (f := fun w => h (Complex.sin (c + w) ^ 2))
        (g := fun w => g (c + w)) hN' (by simpa using hcN)
        (hfN.continuousOn.comp (by fun_prop) fun w hw => hw)
        (fun w hw => (hg _ hw).comp_const_add (c : ℂ) w)
        (w := z.im * Complex.I) (show (c : ℂ) + z.im * Complex.I ∈ N by rw [← hzc]; exact hz)
      rw [ampIntegral, heq, ite_eq_left hc, hp, ← hzc]
      simp; ring
    · refine side {z | c < z.re} (isOpen_lt continuous_const (by fun_prop))
        (convex_halfSpace_re_gt c) (fun w hw => hcos w hw.1 (ne_of_gt hw.2)) ?_ z ⟨hz, hgt⟩
      exact (frequently_gt_nhds c).mono fun x hx => by simpa using hx
  exact ((hg φ hφN).add_const _).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hNo.mem_nhds hφN) hall)

/-- The derivative in the amplitude, wherever the integrand is holomorphic. -/
theorem hasDerivAt_ampIntegral (K : AmpKernel h R) {φ : ℂ} (hR : Complex.sin φ ^ 2 ∈ R) :
    HasDerivAt (ampIntegral h) (h (Complex.sin φ ^ 2)) φ := by
  by_cases hc : Real.cos φ.re = 0
  · exact K.hasDerivAt_of_cos_eq hc hR
  · exact K.hasDerivAt_of_cos_ne hc hR

end AmpKernel

end OSR.Toolkit
