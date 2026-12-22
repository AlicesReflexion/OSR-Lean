module

public import OSR.HeadSemantics
public import OSR.Interp
public import OSR.Toolkit.AmplitudeIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# `EllipticF`

`F(φ | m) = ∫_0^φ dθ / √(1 - m sin² θ)`, the incomplete elliptic integral of the first kind.  Two
arguments: the amplitude `φ`, then the parameter `m` (the square of the modulus `k`).

Over ℝ (`RealEllipticDomain`), `F(φ | m)` is defined where `1 - m sin² θ > 0` for every `θ` between
`0` and `φ`: for every `φ` when `m < 1`, and for `|φ| < arcsin (1/√m)` when `m ≥ 1`.  Past that
point the integral diverges (`m = 1`) or is not real (`m > 1`; Mathematica returns a complex
number there).

Over ℂ (`ComplexEllipticFDomain`) it is defined where `1 - m sin² φ` is off the cut `(-∞, 0]` of
the square root.  The integral is taken along the path of `OSR.Toolkit.ampIntegral`: along the
real axis to the multiple of `π` nearest to `Re φ`, and from there to `φ` through the points `θ`
with `sin θ = t sin φ`.  So `F(φ + π | m) = F(φ | m) + 2 K(m)`, as in Mathematica; for real `m > 1`,
where the real axis meets the cut, the integrand takes the principal square root on it.  For
`m = 1`, `K(1)` is infinite, so the function is defined for `|Re φ| < π/2` only.

The derivative in `φ` is the integrand wherever the function is defined
(`hasDerivAt_realEllipticF`, `hasDerivAt_complexEllipticF`), and the complex function extends the
real one (`complexEllipticF_ofReal`).

Convention: Mathematica's `EllipticF[φ, m]`.  Checked numerically with Wolfram Engine 15.0: over ℝ
at `(φ, m) = (0.7, 0.5), (0.7, -3), (5, 0.6), (-4, -2), (0.6, 2.5), (1.2, 1), (0.5, 4)`; over ℂ at
110 random points with `|Re φ| ≤ 5`, `|Im φ| ≤ 1.6`, and `m` real in `[-3, 3]` or in the square
`|Re m|, |Im m| ≤ 3`, and at `φ = π/2 + 0.4 i`, `m = 0.3 + i`.  At `m = 1` Mathematica gives
`ComplexInfinity` for `φ = 2` and `φ = 2 + i`.
-/

namespace OSR.Heads

open OSR.Toolkit MeasureTheory Set

/-! ### Over ℝ -/

/-- The pairs `(φ, m)` with `1 - m sin² θ > 0` for all `θ` between `0` and `φ`. -/
def RealEllipticDomain (φ m : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - m * Real.sin (t * φ) ^ 2

theorem RealEllipticDomain.pos {φ m : ℝ} (h : RealEllipticDomain φ m) :
    0 < 1 - m * Real.sin φ ^ 2 := by simpa using h 1 (by simp)

/-- For `m < 1` the domain is all of ℝ. -/
theorem realEllipticDomain_of_lt_one {m : ℝ} (hm : m < 1) (φ : ℝ) : RealEllipticDomain φ m := by
  intro t _
  nlinarith [Real.sin_sq_le_one (t * φ), sq_nonneg (Real.sin (t * φ)),
    mul_nonneg (sub_nonneg.2 hm.le) (sq_nonneg (Real.sin (t * φ)))]

/-- For `|φ| ≤ π/2` it is enough to look at `φ` itself. -/
theorem realEllipticDomain_of_abs_le {φ m : ℝ} (h1 : -(Real.pi / 2) ≤ φ) (h2 : φ ≤ Real.pi / 2)
    (hm : 0 < 1 - m * Real.sin φ ^ 2) : RealEllipticDomain φ m := by
  intro t ht
  have hs : Real.sin (t * φ) ^ 2 ≤ Real.sin φ ^ 2 := by
    have ha : |φ| ≤ Real.pi / 2 := abs_le.2 ⟨h1, h2⟩
    have hb : |t * φ| ≤ |φ| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have he : ∀ y : ℝ, Real.sin y ^ 2 = Real.sin |y| ^ 2 := fun y => by
      rcases abs_choice y with hy | hy <;> simp [hy]
    rw [he, he φ]
    have h0 : 0 ≤ Real.sin |t * φ| :=
      Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    exact pow_le_pow_left₀ h0 (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [abs_nonneg (t * φ), Real.pi_pos]) ha hb) 2
  rcases le_or_gt m 0 with h0 | h0 <;> nlinarith [sq_nonneg (Real.sin (t * φ))]

/-- `F(φ | m)` over ℝ. -/
noncomputable def realEllipticF (φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, (√(1 - m * Real.sin θ ^ 2))⁻¹

theorem hasDerivAt_realEllipticF {φ m : ℝ} (h : RealEllipticDomain φ m) :
    HasDerivAt (fun x => realEllipticF x m) (√(1 - m * Real.sin φ ^ 2))⁻¹ φ := by
  have hc : ∀ x, 0 < 1 - m * Real.sin x ^ 2 →
      ContinuousAt (fun θ => (√(1 - m * Real.sin θ ^ 2))⁻¹) x := fun x hx =>
    ContinuousAt.inv₀ (by fun_prop) (Real.sqrt_pos.2 hx).ne'
  exact hasDerivAt_integral_of_segment (hc _ h.pos) (fun t ht => hc _ (h t ht)) (by fun_prop)

theorem realEllipticF_zero (m : ℝ) : realEllipticF 0 m = 0 := by simp [realEllipticF]

/-! ### Over ℂ -/

/-- The `s` at which `1 - m s` is off the cut of the square root. -/
def ellipticPlane (m : ℂ) : Set ℂ := {s | 1 - m * s ∈ Complex.slitPlane}

theorem isOpen_ellipticPlane (m : ℂ) : IsOpen (ellipticPlane m) :=
  Complex.isOpen_slitPlane.preimage (f := fun s => 1 - m * s) (by fun_prop)

theorem ellipticPlane_radial {m s : ℂ} (hs : s ∈ ellipticPlane m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : ℂ) * s ∈ ellipticPlane m := by
  have := Complex.starConvex_one_slitPlane.add_smul_mem (y := -(m * s))
    (by rw [← sub_eq_add_neg]; exact hs) ht.1 ht.2
  change 1 - m * (t * s) ∈ Complex.slitPlane
  convert this using 1
  simp [Complex.real_smul]; ring

theorem ellipticRoot_ne_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) : FnC.sqrt z ≠ 0 := by
  simp [FnC.sqrt, Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hz]

theorem differentiableOn_ellipticRoot (m : ℂ) :
    DifferentiableOn ℂ (fun s => FnC.sqrt (1 - m * s)) (ellipticPlane m) := fun s hs =>
  (DifferentiableAt.cpow_const (f := fun s => 1 - m * s) (by fun_prop)
    hs).differentiableWithinAt

theorem ellipticF_kernel (m : ℂ) :
    AmpKernel (fun s => (FnC.sqrt (1 - m * s))⁻¹) (ellipticPlane m) where
  isOpen := isOpen_ellipticPlane m
  diff := (differentiableOn_ellipticRoot m).fun_inv fun _ hs => ellipticRoot_ne_zero hs
  radial _ hs _ ht := ellipticPlane_radial hs ht

/-- The pairs `(φ, m)` at which `F(φ | m)` is defined. -/
def ComplexEllipticFDomain (φ m : ℂ) : Prop :=
  1 - m * Complex.sin φ ^ 2 ∈ Complex.slitPlane ∧ (m = 1 → |φ.re| < Real.pi / 2)

/-- `F(φ | m)` over ℂ. -/
noncomputable def complexEllipticF (φ m : ℂ) : ℂ :=
  ampIntegral (fun s => (FnC.sqrt (1 - m * s))⁻¹) φ

theorem hasDerivAt_complexEllipticF {φ m : ℂ} (h : ComplexEllipticFDomain φ m) :
    HasDerivAt (fun z => complexEllipticF z m) (FnC.sqrt (1 - m * Complex.sin φ ^ 2))⁻¹ φ :=
  (ellipticF_kernel m).hasDerivAt_ampIntegral h.1

theorem ofReal_sin_sq_mem_ellipticPlane {φ m : ℝ} :
    Complex.sin φ ^ 2 ∈ ellipticPlane m ↔ 0 < 1 - m * Real.sin φ ^ 2 := by
  change 1 - (m : ℂ) * Complex.sin φ ^ 2 ∈ Complex.slitPlane ↔ _
  rw [← Complex.ofReal_sin, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]

theorem ellipticRoot_ofReal {θ m : ℝ} (h : 0 < 1 - m * Real.sin θ ^ 2) :
    FnC.sqrt (1 - (m : ℂ) * Complex.sin θ ^ 2) = (√(1 - m * Real.sin θ ^ 2) : ℝ) := by
  rw [FnC.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow h.le]
  norm_num

/-- For `m ≥ 1` the real domain ends before `±π/2`. -/
theorem RealEllipticDomain.abs_lt {φ m : ℝ} (h : RealEllipticDomain φ m) (hm : 1 ≤ m) :
    |φ| < Real.pi / 2 := by
  by_contra hc
  have hc := not_lt.1 hc
  have hp : 0 < |φ| := lt_of_lt_of_le (by linarith [Real.pi_pos]) hc
  have h1 := h (Real.pi / 2 / |φ|) ⟨by positivity, (div_le_one hp).2 hc⟩
  have hs : Real.sin (Real.pi / 2 / |φ| * φ) ^ 2 = 1 := by
    rcases abs_choice φ with ha | ha <;> rw [ha] at hp ⊢
    · rw [div_mul_cancel₀ _ hp.ne', Real.sin_pi_div_two, one_pow]
    · rw [show Real.pi / 2 / -φ * φ = -(Real.pi / 2) by
        have : φ ≠ 0 := by rintro rfl; simp at hp
        field_simp]
      simp
  rw [hs] at h1
  linarith

/-- On the real domain the integral over ℂ is the one along the real axis. -/
theorem ampIntegral_ofReal_elliptic {k : ℂ → ℂ} {g : ℝ → ℝ} {φ m : ℝ}
    (K : AmpKernel k (ellipticPlane m)) (h : RealEllipticDomain φ m)
    (hk : ∀ θ : ℝ, 0 < 1 - m * Real.sin θ ^ 2 → k (Complex.sin θ ^ 2) = g θ) :
    ampIntegral k φ = (∫ θ in (0 : ℝ)..φ, g θ : ℝ) := by
  have h1 : ampIntegral k φ = ampReal k φ := by
    rcases lt_or_ge m 1 with hm | hm
    · refine K.ampIntegral_ofReal ?_ φ
      change 1 - (m : ℂ) * 1 ∈ Complex.slitPlane
      rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
      linarith
    · exact K.ampIntegral_ofReal_of_strip (h.abs_lt hm) (ofReal_sin_sq_mem_ellipticPlane.2 h.pos)
  rw [h1, ampReal, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [← segment_eq_uIcc, segment_eq_image'] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact hk _ (by simpa using h t ht)

/-- The complex function extends the real one. -/
theorem complexEllipticF_ofReal {φ m : ℝ} (h : RealEllipticDomain φ m) :
    complexEllipticF φ m = realEllipticF φ m :=
  ampIntegral_ofReal_elliptic (g := fun θ => (√(1 - m * Real.sin θ ^ 2))⁻¹) (ellipticF_kernel m) h
    fun θ hθ => by rw [ellipticRoot_ofReal hθ, Complex.ofReal_inv]

/-- RUBI's `EllipticF[φ, m]`. -/
noncomputable def ellipticF : HeadSem where
  sym := ⟨"rubi1", "EllipticF"⟩
  real := some (.point (fun xs => match xs with | [φ, m] => realEllipticF φ m | _ => 0)
    (fun xs => match xs with | [φ, m] => RealEllipticDomain φ m | _ => False))
  complex := some (.point (fun xs => match xs with | [φ, m] => complexEllipticF φ m | _ => 0)
    (fun xs => match xs with | [φ, m] => ComplexEllipticFDomain φ m | _ => False))

end OSR.Heads
