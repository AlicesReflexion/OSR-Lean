module

public import OSR.Toolkit.InverseHyperbolicSecantParts

@[expose] public section

/-! # The exponential of `arccosh u` and `arcsinh u`

`exp(arccosh u) = u + √(u - 1) √(u + 1)` and `exp(arcsinh u) = u + √(1 + u²)`. For `u = 1/w` the first one is
`(1 + √(1 - w) √(1 + w))/w`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

structure ExpInverse (I : Interp 𝕜) : Prop where
  arccosh : ∀ u, I.fnDefined .arccosh u → I.exp (I.fn .arccosh u) = u + I.root (-1 + u) 2 * I.root (1 + u) 2
  arcsinh : ∀ u, I.fnDefined .arcsinh u → I.exp (I.fn .arcsinh u) = u + I.root (1 + u ^ 2) 2
  int : ∀ (k : ℤ) z, I.exp (k * z) = I.exp z ^ k
  ne : ∀ z, I.exp z ≠ 0
  /-- `√((1 - w)/(1 + w)) = √(1 - w)/√(1 + w)`. -/
  ratio : ∀ w, RootOK I (1 + -w) → RootOK I (1 + w) → RootOK I ((1 + -w) * (1 + w)⁻¹) ∧
    I.root ((1 + -w) * (1 + w)⁻¹) 2 = I.root (1 + -w) 2 * (I.root (1 + w) 2)⁻¹

theorem ExpInverse.realWith (E : Ext ℝ) : ExpInverse (Interp.real.withExt E) where
  arccosh u h := by
    have h' : 1 ≤ u := h
    change Real.exp (Real.arcosh u) = u + √(-1 + u) * √(1 + u)
    rw [Real.exp_arcosh h', ← Real.sqrt_mul (by linarith)]
    congr 2
    ring
  arcsinh u _ := Real.exp_arsinh u
  int k z := real_exp_intCast_mul k z
  ne z := Real.exp_ne_zero z
  ratio w h1 h2 := by
    rw [rootOK_real] at h1 h2 ⊢
    exact ⟨mul_pos h1 (inv_pos.2 h2), by
      change √_ = √_ * (√_)⁻¹
      rw [Real.sqrt_mul h1.le, Real.sqrt_inv]⟩

theorem ExpInverse.complexWith (E : Ext ℂ) : ExpInverse (Interp.complex.withExt E) where
  arccosh u _ := by
    have := (ComplexArccosh.exp_arccosh u).1
    change Complex.exp (FnC.arccosh u) = u + FnC.sqrt (-1 + u) * FnC.sqrt (1 + u)
    rw [this, add_comm (-1) u, add_comm 1 u, sub_eq_add_neg]
  arcsinh u _ := by
    change Complex.exp (FnC.arcsinh u) = u + FnC.sqrt (1 + u ^ 2)
    have hs := complex_sqrt_sq (1 + u ^ 2)
    rw [FnC.arcsinh, add_comm (u ^ 2) 1]
    refine Complex.exp_log fun h => ?_
    have : (u + FnC.sqrt (1 + u ^ 2)) * (-u + FnC.sqrt (1 + u ^ 2)) = 1 := by linear_combination hs
    rw [h, zero_mul] at this
    exact zero_ne_one this
  int k z := Complex.exp_int_mul z k
  ne z := Complex.exp_ne_zero z
  ratio w h1 h2 := by
    rw [rootOK_complex] at h1 h2 ⊢
    have p1 := complexSqrt_re h1
    have p2 := complexSqrt_re h2
    have q1 := complex_sqrt_sq (1 + -w)
    have q2 := complex_sqrt_sq (1 + w)
    change _ ∧ FnC.sqrt _ = FnC.sqrt _ * (FnC.sqrt _)⁻¹
    have q0 : FnC.sqrt (1 + w) ≠ 0 := fun h => by simp [h] at p2
    have hre : 0 < (FnC.sqrt (1 + -w) * (FnC.sqrt (1 + w))⁻¹).re := by
      have e := congrArg Complex.re (show FnC.sqrt (1 + -w) ^ 2 + FnC.sqrt (1 + w) ^ 2 = 2 by rw [q1, q2]; ring)
      have i := congrArg Complex.im (show FnC.sqrt (1 + -w) ^ 2 + FnC.sqrt (1 + w) ^ 2 = 2 by rw [q1, q2]; ring)
      clear q1 q2
      generalize FnC.sqrt (1 + -w) = p at *
      generalize FnC.sqrt (1 + w) = q at *
      have n0 := Complex.normSq_pos.2 q0
      simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat] at e i
      have k : 0 < p.re * q.re + p.im * q.im := by
        have h3 : p.re * p.im = -(q.re * q.im) := by linarith
        have h4 : (p.re ^ 2 - q.im ^ 2) * (p.re ^ 2 + q.re ^ 2) = 2 * p.re ^ 2 := by
          linear_combination p.re ^ 2 * e + (p.re * p.im - q.re * q.im) * h3
        have h7 : 0 < (p.re ^ 2 - q.im ^ 2) * (p.re ^ 2 + q.re ^ 2) := by rw [h4]; positivity
        have h5 : 0 < p.re ^ 2 - q.im ^ 2 := pos_of_mul_pos_left h7 (by positivity)
        have h6 : p.re * (p.re * q.re + p.im * q.im) = q.re * (p.re ^ 2 - q.im ^ 2) := by
          linear_combination q.im * h3
        have h8 : 0 < p.re * (p.re * q.re + p.im * q.im) := by rw [h6]; exact mul_pos p2 h5
        exact pos_of_mul_pos_right h8 p1.le
      rw [← div_eq_mul_inv, Complex.div_re, ← add_div]
      exact div_pos k n0
    have hsq : (FnC.sqrt (1 + -w) * (FnC.sqrt (1 + w))⁻¹) ^ 2 = (1 + -w) * (1 + w)⁻¹ := by rw [mul_pow, inv_pow, q1, q2]
    refine ⟨?_, sqrt_eq hre hsq⟩
    rw [← hsq]
    generalize FnC.sqrt (1 + -w) * (FnC.sqrt (1 + w))⁻¹ = z at hre
    rw [Complex.mem_slitPlane_iff]
    by_cases hi : z.im = 0
    · left
      simp only [pow_two, Complex.mul_re, hi]
      nlinarith
    · right
      simp only [pow_two, Complex.mul_im]
      intro h0
      exact hi ((mul_eq_zero.1 (by linarith : z.re * z.im = 0)).resolve_left hre.ne')

/-- `exp(arccosh(1/w)) = (1 + √(1 - w) √(1 + w))/w`. -/
theorem ExpInverse.sech (X : ExpInverse I) {w : 𝕜} (h : SechAt I w) (h0 : w ≠ 0) (hf : I.fnDefined .arccosh w⁻¹) :
    I.exp (I.fn .arccosh w⁻¹) = w⁻¹ + I.root (1 + -w) 2 * I.root (1 + w) 2 * w⁻¹ := by
  rw [X.arccosh _ hf, h.prod]
  field_simp

/-- The derivative of `exp(arccosh(1/u))`, and the factor `√(1 + u) √(1/(1 + u)) = 1`. -/
theorem ExpInverse.sech_deriv (X : ExpInverse I) (A : FunCalc I) (hc : CoshCalc I) (ic : InvCalc I) (R : ReciprocalRoots I)
    (S : RootConjugate I) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t)
    (hN : ∀ᶠ v in 𝓝 t, u v ≠ 0 ∧ I.fnDefined .arccosh (u v)⁻¹ ∧ ∃ u', u' ≠ 0 ∧ HasDerivAt u u' v) :
    SechAt I (u t) ∧ HasDerivAt (fun v => I.exp (I.fn .arccosh (u v)⁻¹))
      (-(u' * (u t)⁻¹) * ((u t)⁻¹ + (u t * (I.root (1 + -u t) 2 * I.root (1 + u t) 2))⁻¹)) t ∧
      HasDerivAt (fun v => I.root (1 + u v) 2 * I.root (1 + u v)⁻¹ 2) 0 t := by
  have key : ∀ᶠ v in 𝓝 t, SechAt I (u v) ∧ ArcInv I .arccosh (-1) u (deriv u v) (I.root (-1 + (u v)⁻¹) 2 * I.root (1 + (u v)⁻¹) 2) v := by
    refine hN.eventually_nhds.mono fun v hv => ?_
    obtain ⟨u0, hf, w, w0, hw⟩ := hv.self_of_nhds
    have hd := hv.mono fun _ h => h.2.1
    have z0 := hc.ne _ _ v hd (hw.fun_inv u0) (div_ne_zero (neg_ne_zero.2 w0) (pow_ne_zero 2 u0))
    exact ⟨hc.sechAt R S u0 hf z0, hw.deriv ▸ hc.arccosh_inverse ic hw w0 u0 hd⟩
  obtain ⟨h, ha⟩ := key.self_of_nhds
  obtain ⟨u0, hf, -⟩ := hN.self_of_nhds
  refine ⟨h, ((A.exp _).comp t ha.deriv).congr_deriv ?_, (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq (key.mono fun v hv => hv.1.one)⟩
  rw [X.sech h u0 hf, hu.deriv]
  have p0 := h.prod_ne
  have p1 := h.prod
  rw [p1] at p0 ⊢
  generalize I.root (-1 + _) 2 * I.root _ 2 = s at *
  have s0 := right_ne_zero_of_mul p0
  field_simp
  ring

end OSR.Toolkit
