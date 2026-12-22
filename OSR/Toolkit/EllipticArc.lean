module

public import OSR.Toolkit.Elliptic

@[expose] public section

/-! # `EllipticF` and `EllipticE` at the amplitudes `arcsin (w x)` and `arctan (w x)`

`arcsinF`/`arcsinE` are the derivatives for `arcsin (w x)` and any differentiable `w`, over both
domains, in terms of `1 - w²` and `1 - m w²`.  `arctanF_real`/`arctanE_real` are those for
`arctan (w x)` over ℝ, in terms of `1 + w²` and `1 + (1 - m) w²`.  `RootSub` splits the square root
of a quotient `(X - δ)/X` with `δ > 0`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop} {m t w' : 𝕜} {w : 𝕜 → 𝕜}

/-- The square root is defined at `u`, and is not zero. -/
def RootOK (I : Interp 𝕜) (u : 𝕜) : Prop := I.rootDefined u 2 ∧ u ≠ 0

theorem RootOK.ne (R : EllipticRoot I P) {u : 𝕜} (h : RootOK I u) : I.root u 2 ≠ 0 :=
  R.root_ne h.1 h.2

theorem RootOK.of_pos (R : EllipticRoot I P) {u : 𝕜} (h : I.lt 0 u) : RootOK I u := R.pos u h

theorem RootOK.of_ne (R : EllipticRoot I P) {u : 𝕜} (h : I.rootDefined u 2)
    (h0 : I.root u 2 ≠ 0) : RootOK I u :=
  ⟨h, fun h1 => h0 (by rw [← pow_eq_zero_iff two_ne_zero, R.sq u h, h1])⟩

/-- A positive factor of a radicand. -/
theorem RootOK.of_mul (R : EllipticRoot I P) {c u v : 𝕜} (hc : I.lt 0 c) (h : v = c * u)
    (hv : RootOK I v) : RootOK I u ∧ I.root v 2 = I.root c 2 * I.root u 2 := by
  subst h
  obtain ⟨h1, h2⟩ := R.mul _ _ hc hv.1
  exact ⟨⟨h1, right_ne_zero_of_mul hv.2⟩, h2⟩

/-- Products, inverses, and differences of positive numbers. -/
structure PosCalc (I : Interp 𝕜) : Prop where
  mul : ∀ u v, I.lt 0 u → I.lt 0 v → I.lt 0 (u * v)
  inv : ∀ u, I.lt 0 u → I.lt 0 u⁻¹
  sub : ∀ u v, I.lt u v → I.lt 0 (v - u)

/-- A positive multiple of a radicand. -/
theorem RootOK.mul (R : EllipticRoot I P) (S : PosCalc I) {c u : 𝕜} (hc : I.lt 0 c)
    (hu : RootOK I u) : RootOK I (c * u) ∧ I.root (c * u) 2 = I.root c 2 * I.root u 2 := by
  have h0 := (R.pos c hc).2
  have h1 : c⁻¹ * (c * u) = u := inv_mul_cancel_left₀ h0 u
  have h2 := (R.mul c⁻¹ (c * u) (S.inv _ hc) (by rw [h1]; exact hu.1)).1
  exact ⟨⟨h2, mul_ne_zero h0 hu.2⟩, (R.mul c u hc h2).2⟩

theorem PosCalc.real (E : Ext ℝ) : PosCalc (Interp.real.withExt E) where
  mul _ _ h1 h2 := mul_pos (α := ℝ) h1 h2
  inv _ h := (_root_.inv_pos (G₀ := ℝ)).2 h
  sub _ _ h := (_root_.sub_pos (α := ℝ)).2 h

theorem PosCalc.complex (E : Ext ℂ) : PosCalc (Interp.complex.withExt E) where
  mul u v h1 h2 := by
    obtain ⟨-, h1, h3⟩ := h1
    obtain ⟨-, h2, h4⟩ := h2
    have h3 : 0 < u.re := h3
    have h4 : 0 < v.re := h4
    refine ⟨rfl, ?_, ?_⟩
    · rw [Complex.mul_im, h1, h2]; simp
    · change 0 < (u * v).re
      rw [Complex.mul_re, h1]; simpa using mul_pos h3 h4
  inv u h := by
    obtain ⟨-, h1, h2⟩ := h
    have h2 : 0 < u.re := h2
    refine ⟨rfl, by rw [Complex.inv_im, h1]; simp, ?_⟩
    change 0 < (u⁻¹).re
    rw [Complex.inv_re]
    exact div_pos h2 (Complex.normSq_pos.2 fun h => by rw [h] at h2; simp at h2)
  sub u v h := by
    obtain ⟨h1, h2, h3⟩ := h
    have h3 : u.re < v.re := h3
    refine ⟨rfl, by rw [Complex.sub_im, h1, h2, sub_zero], ?_⟩
    change 0 < (v - u).re
    rw [Complex.sub_re]; linarith

namespace EllipticCalc

theorem arcsinF (C : EllipticCalc I F E DF DE)
    (h1 : ∀ᶠ v in 𝓝 t, RootOK I (1 - w v ^ 2)) (h2 : ∀ᶠ v in 𝓝 t, RootOK I (1 - m * w v ^ 2))
    (hw : HasDerivAt w w' t) :
    (∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (w v)) ∧ (∀ᶠ v in 𝓝 t, DF (I.fn .arcsin (w v)) m) ∧
      HasDerivAt (fun v => F (I.fn .arcsin (w v)) m)
        ((I.root (1 - m * w t ^ 2) 2)⁻¹ * ((I.root (1 - w t ^ 2) 2)⁻¹ * w')) t := by
  have hd : ∀ᶠ v in 𝓝 t, DF (I.fn .arcsin (w v)) m :=
    (h1.and h2).mono fun v h => C.dom_arcsin _ _ h.1.1 h.1.2 h.2.1 h.2.2
  obtain ⟨b1, b2⟩ := C.arcsin _ h1.self_of_nhds.1 h1.self_of_nhds.2
  refine ⟨h1.mono fun v h => (C.arcsin _ h.1 h.2).1, hd, ?_⟩
  exact ((C.derivF _ _ hd.self_of_nhds).comp t (b2.comp t hw)).congr_deriv
    (by rw [C.sin_arcsin _ b1])

theorem arcsinE (C : EllipticCalc I F E DF DE)
    (h1 : ∀ᶠ v in 𝓝 t, RootOK I (1 - w v ^ 2)) (h2 : ∀ᶠ v in 𝓝 t, RootOK I (1 - m * w v ^ 2))
    (hw : HasDerivAt w w' t) :
    (∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (w v)) ∧ (∀ᶠ v in 𝓝 t, DE (I.fn .arcsin (w v)) m) ∧
      HasDerivAt (fun v => E (I.fn .arcsin (w v)) m)
        (I.root (1 - m * w t ^ 2) 2 * ((I.root (1 - w t ^ 2) 2)⁻¹ * w')) t := by
  have hd : ∀ᶠ v in 𝓝 t, DE (I.fn .arcsin (w v)) m :=
    (h1.and h2).mono fun v h => C.toE _ _ (C.dom_arcsin _ _ h.1.1 h.1.2 h.2.1 h.2.2)
  obtain ⟨b1, b2⟩ := C.arcsin _ h1.self_of_nhds.1 h1.self_of_nhds.2
  refine ⟨h1.mono fun v h => (C.arcsin _ h.1 h.2).1, hd, ?_⟩
  exact ((C.derivE _ _ hd.self_of_nhds).comp t (b2.comp t hw)).congr_deriv
    (by rw [C.sin_arcsin _ b1])

/-! #### `w = q √X`, for radicands `r = c (1 - q² X)` and `s = a (1 - m q² X)` with `c, a > 0` -/

section sqrt

variable {a c q X' : 𝕜} {X r s : 𝕜 → 𝕜}

theorem sqrt_data (R : EllipticRoot I P)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (hc : I.lt 0 c) (ha : I.lt 0 a) (hX : HasDerivAt X X' t) (hw : ∀ v, w v = I.root (X v) 2 * q)
    (hr : ∀ v, r v = c * (1 - q ^ 2 * X v)) (hs : ∀ v, s v = a * (1 - m * (q ^ 2 * X v)))
    (x1 : ∀ᶠ v in 𝓝 t, RootOK I (X v)) (r1 : ∀ᶠ v in 𝓝 t, RootOK I (r v))
    (s1 : ∀ᶠ v in 𝓝 t, RootOK I (s v)) :
    (∀ᶠ v in 𝓝 t, RootOK I (1 - w v ^ 2) ∧ I.root (r v) 2 = I.root c 2 * I.root (1 - w v ^ 2) 2) ∧
      (∀ᶠ v in 𝓝 t, RootOK I (1 - m * w v ^ 2) ∧
        I.root (s v) 2 = I.root a 2 * I.root (1 - m * w v ^ 2) 2) ∧
      HasDerivAt w (2⁻¹ * (I.root (X t) 2)⁻¹ * X' * q) t := by
  have h2 : ∀ v, RootOK I (X v) → w v ^ 2 = q ^ 2 * X v := fun v h => by
    rw [hw, mul_pow, R.sq _ h.1, mul_comm]
  refine ⟨(x1.and r1).mono fun v h => ?_, (x1.and s1).mono fun v h => ?_, ?_⟩
  · exact RootOK.of_mul R hc (by rw [hr, h2 v h.1]) h.2
  · exact RootOK.of_mul R ha (by rw [hs, h2 v h.1]) h.2
  · rw [show w = fun v => I.root (X v) 2 * q from funext hw]
    have h := x1.self_of_nhds
    exact ((Rt _ h.1 h.2).comp t hX).mul_const q

theorem arcsinF_sqrt (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (hc : I.lt 0 c) (ha : I.lt 0 a) (hX : HasDerivAt X X' t) (hw : ∀ v, w v = I.root (X v) 2 * q)
    (hr : ∀ v, r v = c * (1 - q ^ 2 * X v)) (hs : ∀ v, s v = a * (1 - m * (q ^ 2 * X v)))
    (x1 : ∀ᶠ v in 𝓝 t, RootOK I (X v)) (r1 : ∀ᶠ v in 𝓝 t, RootOK I (r v))
    (s1 : ∀ᶠ v in 𝓝 t, RootOK I (s v)) :
    (∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (w v)) ∧ (∀ᶠ v in 𝓝 t, DF (I.fn .arcsin (w v)) m) ∧
      HasDerivAt (fun v => F (I.fn .arcsin (w v)) m)
        (I.root a 2 * (I.root (s t) 2)⁻¹ * (I.root c 2 * (I.root (r t) 2)⁻¹) *
          (2⁻¹ * (I.root (X t) 2)⁻¹ * X' * q)) t := by
  obtain ⟨h1, h2, h3⟩ := sqrt_data R Rt hc ha hX hw hr hs x1 r1 s1
  obtain ⟨g1, g2, g3⟩ := C.arcsinF (h1.mono fun v h => h.1) (h2.mono fun v h => h.1) h3
  refine ⟨g1, g2, g3.congr_deriv ?_⟩
  rw [h1.self_of_nhds.2, h2.self_of_nhds.2]
  have := (RootOK.of_pos R hc).ne R
  have := (RootOK.of_pos R ha).ne R
  have := h1.self_of_nhds.1.ne R
  have := h2.self_of_nhds.1.ne R
  field_simp

theorem arcsinE_sqrt (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (hc : I.lt 0 c) (ha : I.lt 0 a) (hX : HasDerivAt X X' t) (hw : ∀ v, w v = I.root (X v) 2 * q)
    (hr : ∀ v, r v = c * (1 - q ^ 2 * X v)) (hs : ∀ v, s v = a * (1 - m * (q ^ 2 * X v)))
    (x1 : ∀ᶠ v in 𝓝 t, RootOK I (X v)) (r1 : ∀ᶠ v in 𝓝 t, RootOK I (r v))
    (s1 : ∀ᶠ v in 𝓝 t, RootOK I (s v)) :
    (∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (w v)) ∧ (∀ᶠ v in 𝓝 t, DE (I.fn .arcsin (w v)) m) ∧
      HasDerivAt (fun v => E (I.fn .arcsin (w v)) m)
        ((I.root a 2)⁻¹ * I.root (s t) 2 * (I.root c 2 * (I.root (r t) 2)⁻¹) *
          (2⁻¹ * (I.root (X t) 2)⁻¹ * X' * q)) t := by
  obtain ⟨h1, h2, h3⟩ := sqrt_data R Rt hc ha hX hw hr hs x1 r1 s1
  obtain ⟨g1, g2, g3⟩ := C.arcsinE (h1.mono fun v h => h.1) (h2.mono fun v h => h.1) h3
  refine ⟨g1, g2, g3.congr_deriv ?_⟩
  rw [h1.self_of_nhds.2, h2.self_of_nhds.2]
  have := (RootOK.of_pos R hc).ne R
  have := (RootOK.of_pos R ha).ne R
  have := h1.self_of_nhds.1.ne R
  have := h2.self_of_nhds.1.ne R
  field_simp

end sqrt

end EllipticCalc

/-! ### `arctan`, over ℝ -/

theorem sin_arctan_sq (y : ℝ) : Real.sin (Real.arctan y) ^ 2 = y ^ 2 / (1 + y ^ 2) := by
  have h : 0 < 1 + y ^ 2 := by positivity
  rw [Real.sin_arctan, div_pow, Real.sq_sqrt h.le]

theorem arctan_dom_real {y m : ℝ} (h : 0 < 1 + (1 - m) * y ^ 2) :
    Heads.RealEllipticDomain (Real.arctan y) m := by
  have h1 : 0 < 1 + y ^ 2 := by positivity
  refine Heads.realEllipticDomain_of_abs_le (Real.neg_pi_div_two_lt_arctan y).le
    (Real.arctan_lt_pi_div_two y).le ?_
  rw [sin_arctan_sq, show 1 - m * (y ^ 2 / (1 + y ^ 2)) = (1 + (1 - m) * y ^ 2) / (1 + y ^ 2) by
    field_simp; ring]
  exact div_pos h h1

section real

variable {m t w' : ℝ} {w : ℝ → ℝ}

private theorem arctan_root (h : 0 < 1 + (1 - m) * w t ^ 2) :
    √(1 - m * Real.sin (Real.arctan (w t)) ^ 2) = √(1 + (1 - m) * w t ^ 2) / √(1 + w t ^ 2) := by
  have h1 : 0 < 1 + w t ^ 2 := by positivity
  rw [sin_arctan_sq, show 1 - m * (w t ^ 2 / (1 + w t ^ 2)) =
    (1 + (1 - m) * w t ^ 2) / (1 + w t ^ 2) by field_simp; ring, Real.sqrt_div h.le]

theorem arctanF_real (h : 0 < 1 + (1 - m) * w t ^ 2) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun v => Heads.realEllipticF (Real.arctan (w v)) m)
      (w' / (√(1 + (1 - m) * w t ^ 2) * √(1 + w t ^ 2))) t := by
  have h1 : 0 < 1 + w t ^ 2 := by positivity
  refine (HasDerivAt.comp (h := fun v => Real.arctan (w v)) (h₂ := fun z => Heads.realEllipticF z m)
    t (Heads.hasDerivAt_realEllipticF (arctan_dom_real h)) hw.arctan).congr_deriv ?_
  rw [arctan_root h]
  have h2 := (Real.sqrt_pos.2 h1).ne'
  have h3 := (Real.sqrt_pos.2 h).ne'
  have h4 := Real.sq_sqrt h1.le
  have := h1.ne'
  field_simp
  linear_combination w' * h4

theorem arctanE_real (h : 0 < 1 + (1 - m) * w t ^ 2) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun v => Heads.realEllipticE (Real.arctan (w v)) m)
      (√(1 + (1 - m) * w t ^ 2) * w' / (√(1 + w t ^ 2) * (1 + w t ^ 2))) t := by
  have h1 : 0 < 1 + w t ^ 2 := by positivity
  refine (HasDerivAt.comp (h := fun v => Real.arctan (w v)) (h₂ := fun z => Heads.realEllipticE z m)
    t (Heads.hasDerivAt_realEllipticE _ m) hw.arctan).congr_deriv ?_
  rw [arctan_root h]
  have h2 := (Real.sqrt_pos.2 h1).ne'
  have := h1.ne'
  field_simp

end real

/-! ### The square root of a quotient -/

/-- `√(1 - δ/X) = √(X - δ)/√X` for `δ > 0`. -/
def RootSub (I : Interp 𝕜) : Prop := ∀ X δ, I.lt 0 δ → RootOK I X → RootOK I (X - δ) →
  RootOK I (1 - δ * X⁻¹) ∧ I.root (1 - δ * X⁻¹) 2 = I.root (X - δ) 2 * (I.root X 2)⁻¹

theorem RootSub.real (E : Ext ℝ) : RootSub (Interp.real.withExt E) := by
  intro X δ _ h1 h2
  have h3 : 0 < X := lt_of_le_of_ne h1.1.2 (Ne.symm h1.2)
  have h4 : 0 < X - δ := lt_of_le_of_ne h2.1.2 (Ne.symm h2.2)
  have h5 : 1 - δ * X⁻¹ = (X - δ) / X := by field_simp
  have h6 : 0 < 1 - δ * X⁻¹ := h5 ▸ div_pos h4 h3
  refine ⟨⟨⟨h1.1.1, h6.le⟩, h6.ne'⟩, ?_⟩
  change √(1 - δ * X⁻¹) = √(X - δ) * (√X)⁻¹
  rw [h5, Real.sqrt_div h4.le, div_eq_mul_inv]

theorem RootSub.complex (E : Ext ℂ) : RootSub (Interp.complex.withExt E) := by
  intro X δ hδ h1 h2
  have hre : ∀ {z : ℂ}, z ∈ Complex.slitPlane → 0 < (FnC.sqrt z).re := fun {z} hz => by
    have h0 := Complex.slitPlane_ne_zero hz
    rw [FnC.sqrt, Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.1 hz).1
    have : (Complex.log z * 2⁻¹).im = Complex.arg z / 2 := by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]
      ring
    rw [this]
    constructor <;> linarith
  have hsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => by simp [FnC.sqrt]
  have hd : δ.im = 0 := by simpa using hδ.2.1
  have s1 := hre (h1.1.2.resolve_right h1.2)
  have s2 := hre (h2.1.2.resolve_right h2.2)
  have q1 := hsq X
  have q2 := hsq (X - δ)
  have hX : FnC.sqrt X ≠ 0 := fun h => by rw [h] at s1; simp at s1
  generalize ha : FnC.sqrt X = a at *
  generalize hb : FnC.sqrt (X - δ) = b at *
  have i1 : 2 * a.re * a.im = X.im := by rw [← q1, pow_two, Complex.mul_im]; ring
  have i2 : 2 * b.re * b.im = X.im := by
    have : (X - δ).im = X.im := by rw [Complex.sub_im, hd, sub_zero]
    rw [← this, ← q2, pow_two, Complex.mul_im]; ring
  have h3 : 0 ≤ a.im * b.im := by
    have : 0 ≤ (4 * (a.re * b.re)) * (a.im * b.im) := by
      rw [show 4 * (a.re * b.re) * (a.im * b.im) = X.im * X.im by
        linear_combination (2 * b.re * b.im) * i1 + X.im * i2]
      exact mul_self_nonneg _
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hr : 0 < (b * a⁻¹).re := by
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]
    have := Complex.normSq_pos.2 hX
    rw [show b.re * (a.re / Complex.normSq a) - b.im * (-a.im / Complex.normSq a) =
      (a.re * b.re + a.im * b.im) / Complex.normSq a by ring]
    exact div_pos (by positivity) this
  have h5 : (b * a⁻¹) ^ 2 = 1 - δ * X⁻¹ := by
    rw [mul_pow, inv_pow, q1, q2]
    have := h1.2
    field_simp
  have h6 : (1 - δ * X⁻¹ : ℂ) ≠ 0 := fun h => by
    rw [← h5] at h
    rw [pow_eq_zero_iff two_ne_zero] at h
    rw [h] at hr; simp at hr
  have h7 : FnC.sqrt (1 - δ * X⁻¹) = b * a⁻¹ := by
    rw [← h5]; exact Complex.sq_cpow_two_inv hr
  refine ⟨⟨⟨h1.1.1, .inl ?_⟩, h6⟩, by
    change FnC.sqrt _ = FnC.sqrt _ * (FnC.sqrt _)⁻¹
    rw [ha, hb, h7]⟩
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  have e1 : ((b * a⁻¹) ^ 2).re = (b * a⁻¹).re ^ 2 - (b * a⁻¹).im ^ 2 := by
    rw [pow_two, Complex.mul_re]; ring
  have e2 : ((b * a⁻¹) ^ 2).im = 2 * (b * a⁻¹).re * (b * a⁻¹).im := by
    rw [pow_two, Complex.mul_im]; ring
  rw [h5] at e1 e2
  rw [hc.2] at e2
  have : (b * a⁻¹).im = 0 := by
    rcases mul_eq_zero.1 e2.symm with h | h
    · linarith
    · exact h
  rw [this] at e1
  nlinarith [hc.1]

end OSR.Toolkit
