module

public import OSR.Toolkit.EllipticCubic
public import OSR.Toolkit.PiecewiseLinear
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Roots of two piecewise linear functions

For `u' = a` and `v' = b`, the derivatives of `arctan` and `arctanh` at `√v/q` and at
`q √u/(a √v)`, where `g` is one of them: `g' = 1/(1 + ε z²)` with `ε = 1` or `ε = -1`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {u v g : 𝕜 → 𝕜} {a b k q ε t : 𝕜}

/-- For `1/(u √v)`, with `q² = ε (b u - a v)/a`. -/
theorem linear_root_deriv (R : EllipticRoot I P)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (hu0 : u t ≠ 0) (hv : HasDerivAt v b t) (hvt : RootOK I (v t)) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (hε : ε ^ 2 = 1) (q0 : q ≠ 0) (hq : q ^ 2 = ε * k) (hk : b * u t + -1 * a * v t = a * k)
    (hg : HasDerivAt g (1 + ε * (I.root (v t) 2 * q⁻¹) ^ 2)⁻¹ (I.root (v t) 2 * q⁻¹)) :
    HasDerivAt (fun y => ε * 2 * g (I.root (v y) 2 * q⁻¹) * (a * q)⁻¹) (u t * I.root (v t) 2)⁻¹ t := by
  have h1 : HasDerivAt (fun y => I.root (v y) 2 * q⁻¹) _ t := ((Rt _ hvt.1 hvt.2).comp t hv).mul_const q⁻¹
  refine (((hg.comp t h1).const_mul (ε * 2)).mul_const (a * q)⁻¹).congr_deriv ?_
  have w0 := hvt.ne R
  have hw := R.sq _ hvt.1
  have h2 := R.two_ne
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  have k0 : k ≠ 0 := fun h => pow_ne_zero 2 q0 (by rw [hq, h, mul_zero])
  have e : 1 + ε * (I.root (v t) 2 * q⁻¹) ^ 2 = b * u t * (a * k)⁻¹ := by
    rw [mul_pow, inv_pow, hq, hw]
    field_simp
    linear_combination -hk
  rw [e]
  have hq' : q * q = ε * k := by rw [← hq]; ring
  generalize I.root (v t) 2 = w at w0 ⊢
  field_simp
  rw [hq]

/-- For `1/(√u √v)`, with `q² = -ε a b`. -/
theorem linear_roots_deriv (R : EllipticRoot I P)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) (hut : RootOK I (u t)) (hvt : RootOK I (v t))
    (a0 : a ≠ 0) (hε : ε ^ 2 = 1) (q0 : q ≠ 0) (hq : q ^ 2 = -(ε * (a * b)))
    (hk : b * u t + -1 * a * v t ≠ 0)
    (hg : HasDerivAt g (1 + ε * (q * I.root (u t) 2 * (a * I.root (v t) 2)⁻¹) ^ 2)⁻¹
      (q * I.root (u t) 2 * (a * I.root (v t) 2)⁻¹)) :
    HasDerivAt (fun y => 2 * q⁻¹ * g (q * I.root (u y) 2 * (a * I.root (v y) 2)⁻¹))
      (I.root (u t) 2 * I.root (v t) 2)⁻¹ t := by
  have w0 := hvt.ne R
  have z0 := hut.ne R
  have h1 : HasDerivAt (fun y => q * I.root (u y) 2 * (a * I.root (v y) 2)⁻¹) _ t :=
    (((Rt _ hut.1 hut.2).comp t hu).const_mul q).fun_mul
      ((((Rt _ hvt.1 hvt.2).comp t hv).const_mul a).fun_inv (mul_ne_zero a0 w0))
  refine ((hg.comp t h1).const_mul (2 * q⁻¹)).congr_deriv ?_
  have hw := R.sq _ hvt.1
  have hz := R.sq _ hut.1
  have h2 := R.two_ne
  have v0 := hvt.2
  have hk' : a * v t - b * u t ≠ 0 := fun h => hk (by linear_combination -h)
  have e : 1 + ε * (q * I.root (u t) 2 * (a * I.root (v t) 2)⁻¹) ^ 2 =
      (a * v t - b * u t) * (a * v t)⁻¹ := by
    rw [mul_pow, mul_pow, inv_pow, mul_pow, hq, hw, hz]
    field_simp
    linear_combination -(b * u t) * hε
  rw [e]
  simp only [Function.comp_apply]
  generalize I.root (v t) 2 = w at w0 hw ⊢
  generalize I.root (u t) 2 = z at z0 hz ⊢
  rw [← hw, ← hz] at hk' ⊢
  field_simp
  ring

end

/-! ### `arctan` and `arctanh` off their cuts -/

theorem arctan_off_real (E : Ext ℝ) (z : ℝ) : (Interp.real.withExt E).arctanDefined z ∧
    HasDerivAt (Interp.real.withExt E).arctan (1 + 1 * z ^ 2)⁻¹ z := by
  obtain ⟨h1, h2⟩ := (EllipticCalc.real E).arctan z
    (RootOK.of_pos (EllipticRoot.real E) (u := 1 + z ^ 2) (show (0 : ℝ) < 1 + z ^ 2 by positivity)).1
    (by positivity)
  exact ⟨h1, by simpa using h2⟩

theorem arctan_off_complex (E : Ext ℂ) {z : ℂ} (h : 1 + 1 * z ^ 2 ∈ Complex.slitPlane) :
    (Interp.complex.withExt E).arctanDefined z ∧
      HasDerivAt (Interp.complex.withExt E).arctan (1 + 1 * z ^ 2)⁻¹ z := by
  rw [one_mul] at h ⊢
  exact (EllipticCalc.complex E).arctan z (rootOK_of_slit h).1 (Complex.slitPlane_ne_zero h)

theorem arctanh_off_real (E : Ext ℝ) {z : ℝ} (h : 0 < 1 + -1 * z ^ 2) :
    (Interp.real.withExt E).fnDefined .arctanh z ∧
      HasDerivAt ((Interp.real.withExt E).fn .arctanh) (1 + -1 * z ^ 2)⁻¹ z := by
  have h1 : -1 < z ∧ z < 1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one z).1 (by linarith))
  exact ⟨h1, (InvCalc.real.arctanh z h1).congr_deriv (by ring)⟩

theorem arctanh_off_complex (E : Ext ℂ) {z : ℂ} (h : 1 + -1 * z ^ 2 ∈ Complex.slitPlane) :
    (Interp.complex.withExt E).fnDefined .arctanh z ∧
      HasDerivAt ((Interp.complex.withExt E).fn .arctanh) (1 + -1 * z ^ 2)⁻¹ z := by
  have one : (Interp.complex.withExt .none).lt 0 1 := ⟨rfl, by simp, by simp⟩
  have hy := (SlitCalc.complex .none).mul 1 1 z one one (rootOK_complex.2 (by convert h using 1; ring))
  simp only [rootOK_complex, one_mul] at hy
  exact ⟨⟨hy.2.1, hy.1⟩, (InvCalc.complex.arctanh _ ⟨hy.2.1, hy.1⟩).congr_deriv (by ring)⟩

end OSR.Toolkit
