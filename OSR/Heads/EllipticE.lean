module

public import OSR.Heads.EllipticF

@[expose] public section

/-!
# `EllipticE`

`E(φ | m) = ∫_0^φ √(1 - m sin² θ) dθ`, the incomplete elliptic integral of the second kind.  Two
arguments: the amplitude `φ`, then the parameter `m` (the square of the modulus `k`).  RUBI never
uses the one-argument (complete) form, so this head gives it no meaning.

Over ℝ (`RealEllipticEDomain`), `E(φ | m)` is defined for every `φ` when `m ≤ 1`, and where
`1 - m sin² θ > 0` for every `θ` between `0` and `φ` when `m > 1`.  The end point `m sin² φ = 1` of
that interval is left out: the function is real only on one side of it.

Over ℂ (`ComplexEllipticEDomain`) it is defined where `1 - m sin² φ` is off the cut `(-∞, 0]` of
the square root, by the integral along the same path as `EllipticF` (`OSR/Heads/EllipticF.lean`);
so `E(φ + π | m) = E(φ | m) + 2 E(m)`.

The derivative in `φ` is the integrand wherever the function is defined
(`hasDerivAt_realEllipticE`, `hasDerivAt_complexEllipticE`), and `complexEllipticE_ofReal` says
that the complex function extends the real one.

Convention: Mathematica's `EllipticE[φ, m]`.  Checked numerically with Wolfram Engine 15.0 at the
points listed in `OSR/Heads/EllipticF.lean`, over ℝ also at `(φ, m) = (2, 1), (5, 1), (-4, 1)`,
and over ℂ at `(2 + i, 1)` and `(±π/2 + 0.4 i, 0.3)`.
-/

namespace OSR.Heads

open OSR.Toolkit MeasureTheory Set

/-! ### Over ℝ -/

/-- The pairs `(φ, m)` at which `E(φ | m)` is real with real neighbours. -/
def RealEllipticEDomain (φ m : ℝ) : Prop := m ≤ 1 ∨ RealEllipticDomain φ m

theorem RealEllipticEDomain.nonneg {φ m : ℝ} (h : RealEllipticEDomain φ m) :
    0 ≤ 1 - m * Real.sin φ ^ 2 := by
  rcases h with h | h
  · nlinarith [Real.sin_sq_le_one φ, mul_nonneg (sub_nonneg.2 h) (sq_nonneg (Real.sin φ))]
  · exact h.pos.le

/-- `E(φ | m)` over ℝ. -/
noncomputable def realEllipticE (φ m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, √(1 - m * Real.sin θ ^ 2)

/-- The integrand is continuous everywhere; outside the domain this is about junk values. -/
theorem hasDerivAt_realEllipticE (φ m : ℝ) :
    HasDerivAt (fun x => realEllipticE x m) (√(1 - m * Real.sin φ ^ 2)) φ := by
  have hc : Continuous fun θ => √(1 - m * Real.sin θ ^ 2) := by fun_prop
  exact hasDerivAt_integral_of_segment hc.continuousAt (fun _ _ => hc.continuousAt) hc.measurable

theorem realEllipticE_zero (m : ℝ) : realEllipticE 0 m = 0 := by simp [realEllipticE]

/-! ### Over ℂ -/

theorem ellipticE_kernel (m : ℂ) :
    AmpKernel (fun s => FnC.sqrt (1 - m * s)) (ellipticPlane m) where
  isOpen := isOpen_ellipticPlane m
  diff := differentiableOn_ellipticRoot m
  radial _ hs _ ht := ellipticPlane_radial hs ht

/-- The pairs `(φ, m)` at which `E(φ | m)` is defined. -/
def ComplexEllipticEDomain (φ m : ℂ) : Prop := 1 - m * Complex.sin φ ^ 2 ∈ Complex.slitPlane

/-- `E(φ | m)` over ℂ. -/
noncomputable def complexEllipticE (φ m : ℂ) : ℂ := ampIntegral (fun s => FnC.sqrt (1 - m * s)) φ

theorem hasDerivAt_complexEllipticE {φ m : ℂ} (h : ComplexEllipticEDomain φ m) :
    HasDerivAt (fun z => complexEllipticE z m) (FnC.sqrt (1 - m * Complex.sin φ ^ 2)) φ :=
  (ellipticE_kernel m).hasDerivAt_ampIntegral h

/-- The complex function extends the real one. -/
theorem complexEllipticE_ofReal {φ m : ℝ} (h : RealEllipticDomain φ m) :
    complexEllipticE φ m = realEllipticE φ m :=
  ampIntegral_ofReal_elliptic (g := fun θ => √(1 - m * Real.sin θ ^ 2)) (ellipticE_kernel m) h
    fun _ hθ => ellipticRoot_ofReal hθ

/-- RUBI's `EllipticE[φ, m]`. -/
noncomputable def ellipticE : HeadSem where
  sym := ⟨"rubi1", "EllipticE"⟩
  real := some (.point (fun xs => match xs with | [φ, m] => realEllipticE φ m | _ => 0)
    (fun xs => match xs with | [φ, m] => RealEllipticEDomain φ m | _ => False))
  complex := some (.point (fun xs => match xs with | [φ, m] => complexEllipticE φ m | _ => 0)
    (fun xs => match xs with | [φ, m] => ComplexEllipticEDomain φ m | _ => False))

end OSR.Heads
