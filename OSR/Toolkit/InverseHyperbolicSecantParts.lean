module

public import OSR.Toolkit.EllipticRoot
public import OSR.Toolkit.InverseHyperbolicSecant
public import OSR.Toolkit.ReciprocalRoots

@[expose] public section

/-! # Integration by parts with `arccosh(1/w)`

`arccosh(1/w)' = -w'/(w √(1 - w) √(1 + w))`, and `√(1 - w) √(1 + w) = √(1 - w²)`. The factor `√(1 + w) √(1/(1 + w))` in
RUBI's results is 1 wherever `arccosh(1/w)` has a derivative. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

/-- `√(1 - w²) = √(1 - w) √(1 + w)`. -/
structure RootConjugate (I : Interp 𝕜) : Prop where
  root : ∀ w, RootOK I (1 + -w) → RootOK I (1 + w) →
    RootOK I (1 + -w ^ 2) ∧ I.root (1 + -w ^ 2) 2 = I.root (1 + -w) 2 * I.root (1 + w) 2

theorem RootConjugate.real (E : Ext ℝ) : RootConjugate (Interp.real.withExt E) where
  root w h1 h2 := by
    rw [rootOK_real] at h1 h2 ⊢
    have h : 1 + -w ^ 2 = (1 + -w) * (1 + w) := by ring
    exact ⟨h ▸ mul_pos h1 h2, by rw [h]; exact Real.sqrt_mul h1.le _⟩

theorem RootConjugate.complex (E : Ext ℂ) : RootConjugate (Interp.complex.withExt E) where
  root w h1 h2 := by
    rw [rootOK_complex] at h1 h2 ⊢
    have h : 1 + -w ^ 2 = (1 + -w) * (1 + w) := by ring
    have p1 := complexSqrt_re h1
    have p2 := complexSqrt_re h2
    have q1 := complex_sqrt_sq (1 + -w)
    have q2 := complex_sqrt_sq (1 + w)
    have hre : 0 < (FnC.sqrt (1 + -w) * FnC.sqrt (1 + w)).re := by
      have i1 := congrArg Complex.im q1
      have i2 := congrArg Complex.im q2
      generalize FnC.sqrt (1 + -w) = p at *
      generalize FnC.sqrt (1 + w) = q at *
      simp only [pow_two, Complex.mul_im, Complex.add_im, Complex.one_im, Complex.neg_im, zero_add] at i1 i2
      have h3 : p.re * p.im = -(q.re * q.im) := by linarith
      have h4 : p.im * q.im ≤ 0 := by
        have h5 : (p.re * q.re) * (p.im * q.im) = -(q.re * q.im) ^ 2 := by
          calc _ = (p.re * p.im) * (q.re * q.im) := by ring
            _ = _ := by rw [h3]; ring
        have h6 := mul_pos p1 p2
        by_contra! h7
        nlinarith [mul_pos h6 h7, sq_nonneg (q.re * q.im)]
      rw [Complex.mul_re]
      nlinarith [mul_pos p1 p2]
    have hsq : (FnC.sqrt (1 + -w) * FnC.sqrt (1 + w)) ^ 2 = 1 + -w ^ 2 := by rw [mul_pow, q1, q2, h]
    refine ⟨?_, sqrt_eq hre hsq⟩
    rw [← hsq]
    generalize FnC.sqrt (1 + -w) * FnC.sqrt (1 + w) = z at hre
    rw [Complex.mem_slitPlane_iff]
    by_cases hi : z.im = 0
    · left
      simp only [pow_two, Complex.mul_re, hi]
      nlinarith
    · right
      simp only [pow_two, Complex.mul_im]
      intro h0
      exact hi ((mul_eq_zero.1 (by linarith : z.re * z.im = 0)).resolve_left hre.ne')

/-- The roots at a point `w` where `arccosh(1/w)` is defined and `w ≠ 1`. -/
structure SechAt (I : Interp 𝕜) (w : 𝕜) : Prop where
  minus : RootOK I (1 + -w)
  plus : RootOK I (1 + w)
  inv : RootOK I (1 + w)⁻¹
  one : I.root (1 + w) 2 * I.root (1 + w)⁻¹ 2 = 1
  sq : RootOK I (1 + -w ^ 2)
  root_sq : I.root (1 + -w ^ 2) 2 = I.root (1 + -w) 2 * I.root (1 + w) 2
  prod_ne : I.root (1 + -w) 2 * I.root (1 + w) 2 ≠ 0
  prod : I.root (1 + -w) 2 * I.root (1 + w) 2 = w * (I.root (-1 + w⁻¹) 2 * I.root (1 + w⁻¹) 2)

theorem _root_.OSR.FractionalPower.CoshCalc.sechAt (hc : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I) {w : 𝕜}
    (h0 : w ≠ 0) (hf : I.fnDefined .arccosh w⁻¹) (z0 : -1 + w⁻¹ ≠ 0) : SechAt I w := by
  obtain ⟨r1, r2, r3⟩ := hc.root _ hf
  obtain ⟨k1, k2, k3, k4⟩ := R.arccosh h0 ⟨r1, z0⟩ ⟨r2, r3⟩
  obtain ⟨s1, s2⟩ := S.root w k1 k2
  exact ⟨k1, k2, k3.1, by rw [k3.2, mul_inv_cancel₀ (R.ne _ k2)], s1, s2, mul_ne_zero (R.ne _ k1) (R.ne _ k2), k4⟩

/-- `√(1 - w²)/(w √(1/w - 1) √(1/w + 1)) = 1`. -/
theorem SechAt.ratio {w : 𝕜} (h : SechAt I w) :
    I.root (1 + -w ^ 2) 2 * (w * I.root (-1 + w⁻¹) 2 * I.root (1 + w⁻¹) 2)⁻¹ = 1 := by
  rw [h.root_sq, mul_assoc w, ← h.prod, mul_inv_cancel₀ h.prod_ne]

/-- The derivative of `arccosh(1/(c x))`, and the roots in the integrals by parts. -/
theorem _root_.OSR.FractionalPower.CoshCalc.arcsech_mul (hc : CoshCalc I) (ic : InvCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    {c t : 𝕜} (hN : ∀ᶠ v in 𝓝 t, c * v ≠ 0 ∧ I.fnDefined .arccosh (c * v)⁻¹) :
    SechAt I (c * t) ∧
      HasDerivAt (fun v => I.fn .arccosh (c * v)⁻¹) (-(t * (I.root (1 + -(c * t)) 2 * I.root (1 + c * t) 2))⁻¹) t ∧
      HasDerivAt (fun v => I.root (1 + c * v) 2 * I.root (1 + c * v)⁻¹ 2) 0 t ∧ ∀ᶠ v in 𝓝 t, SechAt I (c * v) := by
  have key : ∀ᶠ v in 𝓝 t, SechAt I (c * v) ∧
      HasDerivAt (fun v => I.fn .arccosh (c * v)⁻¹) (-(v * (I.root (1 + -(c * v)) 2 * I.root (1 + c * v) 2))⁻¹) v := by
    refine hN.eventually_nhds.mono fun v hv => ?_
    obtain ⟨u0, hf⟩ := hv.self_of_nhds
    have c0 := left_ne_zero_of_mul u0
    have hu : HasDerivAt (fun v => c * v) c v := by simpa using (hasDerivAt_id' v).const_mul c
    have z0 := hc.ne _ _ v (hv.mono fun w hw => hw.2) (hu.fun_inv u0) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 2 u0))
    have h := hc.sechAt R S u0 hf z0
    refine ⟨h, (hc.arccosh_inverse ic hu c0 u0 (hv.mono fun w hw => hw.2)).deriv.congr_deriv ?_⟩
    have p0 := h.prod_ne
    rw [h.prod] at p0 ⊢
    have v0 := right_ne_zero_of_mul u0
    generalize I.root (-1 + _) 2 * I.root _ 2 = s at *
    have s0 := right_ne_zero_of_mul p0
    field_simp
  refine ⟨key.self_of_nhds.1, key.self_of_nhds.2, ?_, key.mono fun v hv => hv.1⟩
  exact (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq (key.mono fun v hv => hv.1.one)

end OSR.Toolkit
