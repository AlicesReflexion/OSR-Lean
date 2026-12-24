module

public import OSR.Toolkit.RealTrigRule

@[expose] public section

/-!
# Powers in rules with an inverse function over ℝ

The lemmas give the powers of `cos (arctan w)`, `sin (arctan w)`, `cosh (artanh w)`, and
`sinh (artanh w)` as powers of `1 + w ^ 2`, `1 - w ^ 2`, and `w ^ 2 - 1`.
-/

namespace OSR.FractionalPower.RealRule

open OSR OSR.Calculus Filter Topology

theorem def_ln {A : String → ℝ} (a : Expr) :
    DefinedF Interp.real PowerExt.real A (.app1 .ln a) ↔
      DefinedF Interp.real PowerExt.real A a ∧ 0 < evalF Interp.real PowerExt.real A a := Iff.rfl

/-- `(1 / √u) ^ (2 (q + 1)) = 1 / (u ^ q u)`. -/
theorem inv_sqrt_rpow {u : ℝ} (hu : 0 < u) (q : ℝ) :
    (1 / √u) ^ (2 * (q + 1)) = (u ^ q * u)⁻¹ := by
  rw [one_div, Real.inv_rpow (Real.sqrt_nonneg u), Real.rpow_mul (Real.sqrt_nonneg u),
    Real.rpow_two, Real.sq_sqrt hu.le, Real.rpow_add_one hu.ne']

/-- `(w⁻¹ / √v) ^ (2 (q + 1)) = 1 / (u ^ q u)` for an integer `q` and `u = w ^ 2 v`. -/
theorem div_sqrt_rpow {w u v q : ℝ} (hv : 0 < v) (hw : w ≠ 0) (hu : w ^ 2 * v = u)
    (hq : ∃ k : ℤ, q = k) : (w⁻¹ / √v) ^ (2 * (q + 1)) = (u ^ q * u)⁻¹ := by
  obtain ⟨k, rfl⟩ := hq
  have h0 : u ≠ 0 := hu ▸ mul_ne_zero (pow_ne_zero 2 hw) hv.ne'
  rw [show (2 : ℝ) * (k + 1) = ((2 * (k + 1) : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast,
    Real.rpow_intCast, zpow_mul, ← zpow_add_one₀ h0, ← inv_zpow]
  congr 1
  rw [zpow_ofNat, div_pow, Real.sq_sqrt hv.le, inv_pow, ← hu]
  field_simp

theorem two_mul_int {q : ℝ} (hq : ∃ k : ℤ, q = k) : ∃ k : ℤ, 2 * (q + 1) = k :=
  let ⟨k, h⟩ := hq; ⟨2 * (k + 1), by push_cast; rw [h]⟩

end OSR.FractionalPower.RealRule
