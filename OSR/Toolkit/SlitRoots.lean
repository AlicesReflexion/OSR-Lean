module

public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.SqrtRatio

@[expose] public section

/-! # Square roots of products and quotients of slit-plane numbers

`SlitCalc` lists cases in which `√(U V) = √U √V` or `√(U/V) = √U/√V` holds over ℂ although `U` and
`V` are not real: `U = 1 - n z` and `V = 1 + p z` with `n, p > 0` (the imaginary parts have opposite
signs), and `U = c - y` and `V = c + y` with `c > 0`.  `SlitCalc.quartic` factors
`a + b z + c z²`, and `SlitCalc.sine_data` has the two radicands and the derivative for `EllipticF`
and `EllipticE` at the amplitude `arcsin (cos u / (1 + d sin u))` with `d² = 1`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

structure SlitCalc (I : Interp 𝕜) : Prop where
  two_pos : I.lt 0 2
  /-- A radicand plus a positive number. -/
  add : ∀ X δ, I.lt 0 δ → RootOK I X → RootOK I (X + δ)
  inv : ∀ X, RootOK I X → RootOK I X⁻¹ ∧ I.root X⁻¹ 2 = (I.root X 2)⁻¹
  mul : ∀ n p z, I.lt 0 n → I.lt 0 p → RootOK I ((1 - n * z) * (1 + p * z)) →
    RootOK I (1 - n * z) ∧ RootOK I (1 + p * z) ∧
      I.root ((1 - n * z) * (1 + p * z)) 2 = I.root (1 - n * z) 2 * I.root (1 + p * z) 2
  div : ∀ c y, I.lt 0 c → RootOK I (c - y) → RootOK I (c + y) →
    RootOK I ((c - y) * (c + y)⁻¹) ∧
      I.root ((c - y) * (c + y)⁻¹) 2 = I.root (c - y) 2 * (I.root (c + y) 2)⁻¹
  neg : ∀ u, I.lt u 0 → ¬I.rootDefined u 2
  /-- `a² < β²` for a real `a`: `a² > 0` excludes an imaginary one. -/
  abs : ∀ a β, I.lt 0 (a ^ 2) → I.lt 0 β → I.lt 0 (β ^ 2 - a ^ 2) → I.lt 0 (a + β) ∧ I.lt 0 (β - a)
  sin_two : ∀ u, I.sin (2 * u) = 2 * I.sin u * I.cos u

/-- The square root of a product of positive numbers. -/
theorem root_mul_pos {I : Interp 𝕜} {P : PowerExt I} (R : EllipticRoot I P) (S : PosCalc I)
    {u v : 𝕜} (hu : I.lt 0 u) (hv : I.lt 0 v) : I.root (u * v) 2 = I.root u 2 * I.root v 2 :=
  (R.mul u v hu (R.pos _ (S.mul u v hu hv)).1).2

/-! ### Over ℂ -/

section complex

theorem complexSqrt_eq {z w : ℂ} (hw : 0 < w.re) (h : w ^ 2 = z) : FnC.sqrt z = w := by
  rw [← h]; exact Complex.sq_cpow_two_inv hw

theorem complexSqrt_re {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (FnC.sqrt z).re := by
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

/-- A number with a positive real part is the square root of its square, which is a radicand. -/
theorem complexSqrt_of_re {z w : ℂ} (hw : 0 < w.re) (h : w ^ 2 = z) :
    z ∈ Complex.slitPlane ∧ FnC.sqrt z = w :=
  ⟨h ▸ sq_mem_slitPlane hw, complexSqrt_eq hw h⟩

theorem rootOK_complex {E : Ext ℂ} {z : ℂ} :
    RootOK (Interp.complex.withExt E) z ↔ z ∈ Complex.slitPlane :=
  ⟨fun h => h.1.2.resolve_right h.2, fun h => ⟨⟨intValue?_two_complex, .inl h⟩,
    Complex.slitPlane_ne_zero h⟩⟩

theorem slit_factors {n p : ℝ} {z : ℂ} (hn : 0 < n) (hp : 0 < p)
    (h : (1 - n * z) * (1 + p * z) ∈ Complex.slitPlane) :
    1 - n * z ∈ Complex.slitPlane ∧ 1 + p * z ∈ Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_sub, zero_add] at h ⊢
  by_cases hz : z.im = 0
  · simp only [hz, mul_zero, neg_zero, sub_zero, zero_mul, add_zero, ne_eq, not_true_eq_false,
      or_false] at h ⊢
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h | ⟨h1, h2⟩
    · exact h
    · have h3 := pos_of_mul_pos_right (show 0 < n * z.re by linarith) hn.le
      linarith [mul_pos hp h3]
  · exact ⟨.inr (by simp [hn.ne', hz]), .inr (by simp [hp.ne', hz])⟩

theorem SlitCalc.complex (E : Ext ℂ) : SlitCalc (Interp.complex.withExt E) where
  two_pos := ⟨rfl, by simp, by simp⟩
  add X δ hδ h := by
    obtain ⟨-, h1, h2⟩ := hδ
    have h1 : δ.im = 0 := h1
    have h2 : 0 < δ.re := h2
    rw [rootOK_complex] at h ⊢
    rw [Complex.mem_slitPlane_iff] at h ⊢
    rw [Complex.add_re, Complex.add_im, h1, add_zero]
    exact h.imp (fun h => by linarith) id
  inv X h := by
    rw [rootOK_complex] at h ⊢
    have h1 := complexSqrt_re h
    refine complexSqrt_of_re (w := (FnC.sqrt X)⁻¹) ?_ (by rw [inv_pow, complex_sqrt_sq])
    rw [Complex.inv_re]
    exact div_pos h1 (Complex.normSq_pos.2 fun h => by simp [h] at h1)
  mul n p z hn hp h := by
    obtain ⟨-, n1, n2⟩ := hn
    obtain ⟨-, p1, p2⟩ := hp
    lift n to ℝ using n1
    lift p to ℝ using p1
    have n2 : 0 < n := n2
    have p2 : 0 < p := p2
    rw [rootOK_complex] at h
    obtain ⟨h1, h2⟩ := slit_factors n2 p2 h
    refine ⟨rootOK_complex.2 h1, rootOK_complex.2 h2, complexSqrt_eq ?_ (by
      change (FnC.sqrt _ * FnC.sqrt _) ^ 2 = _
      rw [mul_pow, complex_sqrt_sq, complex_sqrt_sq])⟩
    change 0 < (FnC.sqrt (1 - n * z) * FnC.sqrt (1 + p * z)).re
    have u1 := complexSqrt_re h1
    have v1 := complexSqrt_re h2
    have u2 := congrArg Complex.im (complex_sqrt_sq (1 - n * z))
    have v2 := congrArg Complex.im (complex_sqrt_sq (1 + p * z))
    simp only [pow_two, Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_sub, zero_add] at u2 v2
    rw [Complex.mul_re]
    generalize (FnC.sqrt (1 - n * z)).re = a, (FnC.sqrt (1 - n * z)).im = b,
      (FnC.sqrt (1 + p * z)).re = c, (FnC.sqrt (1 + p * z)).im = d at *
    have h3 : (4 * (a * c)) * (b * d) = -(n * p) * z.im ^ 2 := by
      linear_combination 2 * c * d * u2 - n * z.im * v2
    have h4 : b * d ≤ 0 := by
      by_contra h5
      have := mul_pos (mul_pos four_pos (mul_pos u1 v1)) (not_le.1 h5)
      nlinarith [mul_nonneg (mul_pos n2 p2).le (sq_nonneg z.im)]
    linarith [mul_pos u1 v1]
  div c y hc h1 h2 := by
    obtain ⟨-, c1, c2⟩ := hc
    lift c to ℝ using c1
    have c2 : 0 < c := c2
    rw [rootOK_complex] at h1 h2 ⊢
    have hk := Real.sqrt_pos.2 (inv_pos.2 c2)
    have hk2 := Real.sq_sqrt (inv_pos.2 c2).le
    generalize √c⁻¹ = k at *
    have hk3 : (k : ℂ) ^ 2 * c = 1 := by
      rw [← Complex.ofReal_pow, hk2, Complex.ofReal_inv]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 c2.ne')
    have k0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
    refine complexSqrt_of_re (w := FnC.sqrt (c - y) * (FnC.sqrt (c + y))⁻¹) ?_ (by
      rw [mul_pow, inv_pow, complex_sqrt_sq, complex_sqrt_sq])
    have := (complex_ratio_re (p := FnC.sqrt (c - y) * k) (q := FnC.sqrt (c + y) * k)
      (by simpa using mul_pos (complexSqrt_re h1) hk)
      (by simpa using mul_pos (complexSqrt_re h2) hk) (by
        rw [mul_pow, mul_pow, complex_sqrt_sq, complex_sqrt_sq]
        linear_combination 2 * hk3)).1
    rwa [mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ k0, mul_one] at this
  neg u h h1 := by
    obtain ⟨h2, -, h3⟩ := h
    have h3 : u.re < 0 := h3
    have h2 : u.im = 0 := h2
    rcases h1.2 with h4 | h4
    · rw [Complex.mem_slitPlane_iff] at h4
      rcases h4 with h4 | h4
      · linarith
      · exact h4 h2
    · rw [h4] at h3; simp at h3
  abs a β ha hβ h := by
    obtain ⟨-, a1, a2⟩ := ha
    obtain ⟨-, b1, b2⟩ := hβ
    obtain ⟨-, -, h2⟩ := h
    lift β to ℝ using b1
    have b2 : 0 < β := b2
    have a1 : (a ^ 2).im = 0 := a1
    have a2 : 0 < (a ^ 2).re := a2
    have h2 : 0 < ((β : ℂ) ^ 2 - a ^ 2).re := h2
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at a1 a2 h2
    have a3 : a.im = 0 := by
      have : a.re * a.im = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · rw [h] at a2; nlinarith [mul_self_nonneg a.im]
      · exact h
    have h3 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := a.re) (b := β) (by rw [a3] at h2; linarith) b2.le)
    refine ⟨⟨rfl, by simp [a3], ?_⟩, ⟨rfl, by simp [a3], ?_⟩⟩
    · change 0 < (a + β).re
      rw [Complex.add_re, Complex.ofReal_re]; linarith
    · change 0 < ((β : ℂ) - a).re
      rw [Complex.sub_re, Complex.ofReal_re]; linarith
  sin_two := Complex.sin_two_mul

end complex

/-! ### `√(a + b x² + c x⁴)` with `a > 0 > c` -/

/-- The factors of `a + b z + c z² = a (1 - n z) (1 + p z)`. -/
theorem SlitCalc.quartic {I : Interp 𝕜} {P : PowerExt I} (T : SlitCalc I) (R : EllipticRoot I P)
    (S : PosCalc I) {a b c : 𝕜} (hd : I.lt 0 (b ^ 2 + -(4 * a * c)))
    (hs : I.lt ((b + -I.root (b ^ 2 + -(4 * a * c)) 2) * a⁻¹) 0) (ha : I.lt 0 a) (hc : I.lt c 0) :
    ∃ n p, I.lt 0 n ∧ I.lt 0 p ∧ I.root (b ^ 2 + -(4 * a * c)) 2 + -b = 2 * a * n ∧
      b + -I.root (b ^ 2 + -(4 * a * c)) 2 = -(2 * a * n) ∧
      b + I.root (b ^ 2 + -(4 * a * c)) 2 = 2 * a * p ∧ c = -(a * n * p) ∧
      ∀ z, a + b * z ^ 2 + c * z ^ 4 = a * ((1 - n * z ^ 2) * (1 + p * z ^ 2)) := by
  have hr := R.sq _ (R.pos _ hd).1
  generalize I.root (b ^ 2 + -(4 * a * c)) 2 = r at *
  have a0 := (R.pos a ha).2
  have h2 := (R.pos 2 T.two_pos).2
  have n0 : I.lt 0 ((r - b) * a⁻¹ * 2⁻¹) := by
    refine S.mul _ _ ?_ (S.inv _ T.two_pos)
    have := S.sub _ _ hs
    rwa [show 0 - (b + -r) * a⁻¹ = (r - b) * a⁻¹ by ring] at this
  generalize hn : (r - b) * a⁻¹ * 2⁻¹ = n at *
  have n1 := (R.pos n n0).2
  have hrb : r = b + 2 * a * n := by rw [← hn]; field_simp; ring
  have p0 : I.lt 0 (-c * (a⁻¹ * n⁻¹)) := by
    refine S.mul _ _ ?_ (S.mul _ _ (S.inv _ ha) (S.inv _ n0))
    simpa using S.sub _ _ hc
  generalize hp : -c * (a⁻¹ * n⁻¹) = p at *
  have hc' : c = -(a * n * p) := by rw [← hp]; field_simp
  have hb : b = a * (p - n) := by
    have : 2 * (2 * (a * n)) * (b - a * (p - n)) = 0 := by
      rw [hrb, hc'] at hr; linear_combination hr
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
      (mul_ne_zero h2 (mul_ne_zero h2 (mul_ne_zero a0 n1))))
  refine ⟨n, p, n0, p0, by rw [hrb]; ring, by rw [hrb]; ring, by rw [hrb, hb]; ring, hc', fun z =>
    ?_⟩
  rw [hb, hc']; ring

/-! ### The amplitude `arcsin (cos u / (1 + d sin u))` -/

section sine

variable {I : Interp 𝕜} {P : PowerExt I} {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}
  {a β d e f t : 𝕜}

/-- With `s = d sin u`, `d² = 1`, and `|a| < β`: the two radicands `1 - w²` and `1 - m w²` and the
derivative of `w = cos u / (1 + s)`. -/
theorem SlitCalc.sine_data (T : SlitCalc I) (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P)
    (S : PosCalc I) (Rs : RootSub I) (hd : d ^ 2 = 1) (hβ : I.lt 0 β) (h1 : I.lt 0 (a + β))
    (h2 : I.lt 0 (β - a)) (hs : RootOK I (d * I.sin (e + f * t)))
    (ha : RootOK I (a + β * (d * I.sin (e + f * t)))) :
    let s := d * I.sin (e + f * t)
    let w := I.cos (e + f * t) * (1 + s)⁻¹
    let m := (β + -a) * (a + β)⁻¹
    RootOK I (1 + s) ∧
      (RootOK I (1 - w ^ 2) ∧
        I.root (1 - w ^ 2) 2 = I.root 2 2 * (I.root s 2 * (I.root (1 + s) 2)⁻¹)) ∧
      (RootOK I (1 - m * w ^ 2) ∧ I.root (1 - m * w ^ 2) 2 =
        I.root 2 2 * (I.root (a + β) 2)⁻¹ * (I.root (a + β * s) 2 * (I.root (1 + s) 2)⁻¹)) ∧
      HasDerivAt (fun v => I.cos (e + f * v) * (1 + d * I.sin (e + f * v))⁻¹)
        (-(f * d) * (1 + s)⁻¹) t := by
  intro s w m
  have hS : RootOK I (1 + s) := by rw [add_comm]; exact T.add _ _ R.one_pos hs
  have hS0 := hS.2
  have hβ0 := (R.pos _ hβ).2
  have hab := (R.pos _ h1).2
  have hw : w ^ 2 = (1 - s) * (1 + s)⁻¹ := by
    have hc := C.sq (e + f * t)
    have : I.cos (e + f * t) ^ 2 = (1 - s) * (1 + s) := by
      linear_combination hc + I.sin (e + f * t) ^ 2 * hd
    change (I.cos (e + f * t) * (1 + s)⁻¹) ^ 2 = _
    rw [mul_pow, this]; field_simp
  -- `s / (1 + s) = 1 - 1 / (1 + s)`
  obtain ⟨g1, g2⟩ := Rs (1 + s) 1 R.one_pos hS (by rwa [add_sub_cancel_left])
  rw [add_sub_cancel_left] at g2
  obtain ⟨g3, g4⟩ := RootOK.mul R S T.two_pos g1
  have e1 : 1 - w ^ 2 = 2 * (1 - 1 * (1 + s)⁻¹) := by rw [hw]; field_simp; ring
  -- `(a + β s) / (β (1 + s)) = 1 - (β - a)/β / (1 + s)`
  have p1 := S.mul _ _ h2 (S.inv _ hβ)
  have e2 : a + β * s = β * (1 + s - (β - a) * β⁻¹) := by field_simp; ring
  obtain ⟨g5, g6⟩ := RootOK.of_mul R hβ e2 ha
  obtain ⟨g7, g8⟩ := Rs (1 + s) _ p1 hS g5
  have p2 := S.mul _ _ T.two_pos (S.mul _ _ hβ (S.inv _ h1))
  obtain ⟨g9, g10⟩ := RootOK.mul R S p2 g7
  have e3 : 1 - m * w ^ 2 = 2 * (β * (a + β)⁻¹) * (1 - (β - a) * β⁻¹ * (1 + s)⁻¹) := by
    rw [hw]; change 1 - (β + -a) * (a + β)⁻¹ * _ = _; field_simp; ring
  refine ⟨hS, ⟨e1 ▸ g3, by rw [e1, g4, g2]⟩, ⟨e3 ▸ g9, ?_⟩, ?_⟩
  · have hi := T.inv _ (RootOK.of_pos R h1)
    have r1 := (R.mul 2 (β * (a + β)⁻¹) T.two_pos (RootOK.of_pos R p2).1).2
    have r2 := (R.mul β (a + β)⁻¹ hβ (RootOK.of_pos R (S.mul _ _ hβ (S.inv _ h1))).1).2
    rw [e3, g10, g8, g6, r1, r2, hi.2]; ring
  · have du : HasDerivAt (fun v => e + f * v) f t := by
      simpa using ((hasDerivAt_id t).const_mul f).const_add e
    have dS := (((C.sin _).comp t du).const_mul d).const_add 1
    refine (((C.cos _).comp t du).fun_mul (dS.fun_inv hS0)).congr_deriv ?_
    have hc := C.sq (e + f * t)
    change -I.sin (e + f * t) * f * (1 + d * I.sin (e + f * t))⁻¹ + I.cos (e + f * t) *
      (-(d * (I.cos (e + f * t) * f)) / (1 + d * I.sin (e + f * t)) ^ 2) =
      -(f * d) * (1 + d * I.sin (e + f * t))⁻¹
    have hS0 : 1 + d * I.sin (e + f * t) ≠ 0 := hS0
    have hi := inv_mul_cancel₀ hS0
    rw [div_eq_mul_inv, ← inv_pow]
    generalize (1 + d * I.sin (e + f * t))⁻¹ = i at *
    linear_combination -f * d * i ^ 2 * hc + f * I.sin (e + f * t) * i ^ 2 * hd +
      (f * I.sin (e + f * t) - f * d) * i * hi

end sine

end OSR.Toolkit
