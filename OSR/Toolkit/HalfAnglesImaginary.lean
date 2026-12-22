module

public import OSR.Toolkit.HalfAngles

/-! # Half angles of `arcsinh (c + d x²)` with `c² = -1`

The hyperbolic counterpart of `HalfCalc.arcsin_unit`, for `c = ±i`. -/

@[expose] public section

noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {a b c d m t x A X K R' : 𝕜} {G₁ G₂ GS GC R : 𝕜 → 𝕜}

/-- `θ = arcsinh (c + d x²)` with `c² = -1`. -/
theorem HalfCalc.arcsinh_unit (C : HalfCalc I P) (ht : t ≠ 0) (hd : d ≠ 0) (hc : c ^ 2 = -1)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsinh (c + d * v ^ 2)) :
    HalfArc I c 2 (-(c * 2⁻¹)) d t (fun v => I.fn .arcsinh (c + d * v ^ 2))
      (fun v => I.fn .cosh (I.fn .arcsinh (c + d * v ^ 2) * 2⁻¹) +
        c * I.fn .sinh (I.fn .arcsinh (c + d * v ^ 2) * 2⁻¹))
      (fun v => I.fn .cosh (I.fn .arcsinh (c + d * v ^ 2) * 2⁻¹) +
        -(c * I.fn .sinh (I.fn .arcsinh (c + d * v ^ 2) * 2⁻¹))) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hpq : ∀ θ : 𝕜, (I.fn .cosh (θ * 2⁻¹) + c * I.fn .sinh (θ * 2⁻¹)) *
      (I.fn .cosh (θ * 2⁻¹) + -(c * I.fn .sinh (θ * 2⁻¹))) = I.fn .cosh θ := fun θ => by
    linear_combination -(C.double θ).1.1 + C.fn.hsq (θ * 2⁻¹) - I.fn .sinh (θ * 2⁻¹) ^ 2 * hc
  have h1 : ∀ᶠ v in 𝓝 t, I.fn .cosh (I.fn .arcsinh (c + d * v ^ 2)) ≠ 0 ∧
      HasDerivAt (fun v => I.fn .arcsinh (c + d * v ^ 2))
        (2 * d * v * (I.fn .cosh (I.fn .arcsinh (c + d * v ^ 2)))⁻¹) v := by
    filter_upwards [h] with v hv
    have h5 := (C.inv.arcsinh _ hv).comp v (half_square_deriv c d v)
    rw [C.val.cosh_arcsinh _ hv]
    have h6 := C.inv.arcsinh_root _ hv
    exact ⟨C.inv.root_ne h6.1 h6.2, h5.congr_deriv (by ring)⟩
  obtain ⟨n0, d0⟩ := h1.self_of_nhds
  have hn : ∀ᶠ v in 𝓝 t, (I.fn .cosh (I.fn .arcsinh (c + d * v ^ 2) * 2⁻¹) +
      c * I.fn .sinh (I.fn .arcsinh (c + d * v ^ 2) * 2⁻¹)) ^ 2 = c * d * v ^ 2 :=
    h.mono fun v hv => by
      have h3 := C.val.sinh_arcsinh _ hv
      rw [(C.double _).1.2] at h3
      linear_combination C.fn.hsq (I.fn .arcsinh (c + d * v ^ 2) * 2⁻¹) + c * h3 +
        (I.fn .sinh (I.fn .arcsinh (c + d * v ^ 2) * 2⁻¹) ^ 2 + 1) * hc
  have h3 := hn.self_of_nhds
  have h4 := hpq (I.fn .arcsinh (c + d * t ^ 2))
  have h5 := n0
  rw [← h4] at h5
  have n1 := left_ne_zero_of_mul h5
  have n2 := right_ne_zero_of_mul h5
  have dc := half_comp C.fn.cosh d0
  have ds := half_comp C.fn.sinh d0
  refine ⟨ht, hd, hc0, n1, n2, hn, h1.mono fun v h => by rw [hpq]; exact h.2,
    (dc.fun_add (ds.const_mul c)).congr_deriv ?_,
    (dc.fun_add (ds.const_mul c).fun_neg).congr_deriv ?_⟩
  all_goals
    rw [← h4]
    generalize I.fn .sinh (I.fn .arcsinh (c + d * t ^ 2) * 2⁻¹) = s at *
    generalize I.fn .cosh (I.fn .arcsinh (c + d * t ^ 2) * 2⁻¹) = k at *
    have h2 := C.fn.half
  · have h6 : (k + c * s) * t⁻¹ = c * d * t * (k + c * s)⁻¹ := by
      field_simp; linear_combination h3
    rw [h6, mul_inv]
    have h8 : s + c * k = c * (k + -(c * s)) := by linear_combination s * hc
    have h9 : (k + -(c * s)) * (k + -(c * s))⁻¹ = 1 := mul_inv_cancel₀ n2
    linear_combination (2 * 2⁻¹ * d * t * ((k + c * s)⁻¹ * (k + -(c * s))⁻¹)) * h8 +
      (2 * 2⁻¹ * d * t * c * (k + c * s)⁻¹) * h9 + (d * t * c * (k + c * s)⁻¹) * h2
  · rw [mul_inv]
    have h8 : s + -(c * k) = -c * (k + c * s) := by linear_combination s * hc
    linear_combination (d * t * ((k + c * s)⁻¹ * (k + -(c * s))⁻¹) * (2 * 2⁻¹)) * h8

/-- `cosh` of the integrand's half angle, from the Fresnel terms with `R = √(a + b x)`. -/
theorem HalfCalc.fresnel_unit (C : HalfCalc I P) (hS : IsFresnelS I GS) (hC : IsFresnelC I GC)
    (hu : ∀ y, I.cos (-c * y) = I.fn .cosh y ∧ I.sin (-c * y) = -c * I.fn .sinh y)
    (hb : b ≠ 0) (hc : c ^ 2 = -1) (hm : I.pi * m ^ 2 = -c * b⁻¹) (hR : HasDerivAt R R' t)
    (hs : R t ^ 2 = a + b * x) :
    HasDerivAt (fun v =>
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -(c * I.fn .sinh (a * (b⁻¹ * 2⁻¹)))) * GC (m * R v) -
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + c * I.fn .sinh (a * (b⁻¹ * 2⁻¹))) * GS (m * R v))
      (m * R' * (I.fn .cosh (x * 2⁻¹) + c * I.fn .sinh (x * 2⁻¹))) t := by
  have hz : I.pi * 2⁻¹ * (m * R t) ^ 2 = -c * (a * (b⁻¹ * 2⁻¹) + x * 2⁻¹) := by
    rw [mul_pow, hs, ← half_arg hb]
    linear_combination 2⁻¹ * (a + b * x) * hm
  have d1 := hC.comp (hR.const_mul m)
  have d2 := hS.comp (hR.const_mul m)
  rw [hz] at d1 d2
  rw [(hu _).1, C.cosh_add] at d1
  rw [(hu _).2, C.sinh_add] at d2
  refine ((d1.const_mul _).fun_sub (d2.const_mul _)).congr_deriv ?_
  generalize a * (b⁻¹ * 2⁻¹) = A
  have h := C.fn.hsq A
  linear_combination m * R' * (I.fn .cosh (x * 2⁻¹) + c * I.fn .sinh (x * 2⁻¹)) * h +
    m * R' * I.fn .sinh A * (I.fn .sinh A * I.fn .cosh (x * 2⁻¹) +
      I.fn .cosh A * I.fn .sinh (x * 2⁻¹)) * hc

theorem complex_unit_functions {c : ℂ} (hc : c ^ 2 = -1) (y : ℂ) :
    Complex.cos (-c * y) = Complex.cosh y ∧ Complex.sin (-c * y) = -c * Complex.sinh y := by
  have h : c = Complex.I ∨ c = -Complex.I :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (hc.trans Complex.I_sq.symm)
  rcases h with rfl | rfl
  · rw [neg_mul, Complex.cos_neg, Complex.sin_neg, mul_comm, Complex.cos_mul_I,
      Complex.sin_mul_I]
    exact ⟨rfl, by ring⟩
  · rw [neg_neg, mul_comm, Complex.cos_mul_I, Complex.sin_mul_I]
    exact ⟨rfl, by ring⟩

/-- For real `b ≠ 0`, `-c / b` is imaginary, so its square root is off the branch cut. -/
theorem complex_unit_mem {b c : ℂ} (hc : c ^ 2 = -1) (hb : (b ^ 2).im = 0 ∧ 0 < (b ^ 2).re) :
    -c * b⁻¹ ∈ Complex.slitPlane := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  refine Complex.mem_slitPlane_iff_not_le_zero.2 fun h => ?_
  have h1 : (-c * b⁻¹) ^ 2 * b ^ 2 = -1 := by field_simp; linear_combination hc
  obtain ⟨r, hr⟩ : ∃ r : ℝ, -c * b⁻¹ = r := ⟨(-c * b⁻¹).re, Complex.ext rfl (Complex.le_def.1 h).2⟩
  rw [hr] at h1
  have h2 := congrArg Complex.re h1
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul] at h2
  simp only [Complex.neg_re, Complex.one_re] at h2
  nlinarith [sq_nonneg r, hb.2]

/-- `√π √(z / π) = √z`. -/
theorem complex_sqrt_pi_mul {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z * (Real.pi : ℂ)⁻¹ ∈ Complex.slitPlane ∧
      FnC.sqrt Real.pi * FnC.sqrt (z * (Real.pi : ℂ)⁻¹) = FnC.sqrt z := by
  have hp : (z * (Real.pi : ℂ)⁻¹) ∈ Complex.slitPlane := by
    rw [mul_comm, ← Complex.ofReal_inv]
    rcases hz with h | h
    · exact .inl (by rw [Complex.re_ofReal_mul]; exact mul_pos (inv_pos.2 Real.pi_pos) h)
    · exact .inr (by
        rw [Complex.im_ofReal_mul]; exact mul_ne_zero (inv_ne_zero Real.pi_pos.ne') h)
  have h1 : FnC.sqrt (Real.pi : ℂ) = (√Real.pi : ℝ) :=
    complex_sqrt_unique (by rw [Complex.ofReal_re]; exact Real.sqrt_pos.2 Real.pi_pos)
      (by rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le])
  refine ⟨hp, (complex_sqrt_unique ?_ ?_).symm⟩
  · rw [h1, Complex.re_ofReal_mul]
    exact mul_pos (Real.sqrt_pos.2 Real.pi_pos) (complex_sqrt_re hp)
  · have h2 : ∀ w : ℂ, FnC.sqrt w ^ 2 = w := fun w => by simp [FnC.sqrt]
    have h3 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    rw [mul_pow, h2, h2]
    field_simp

/-- What the rules with `c² = -1` use beyond `HalfCalc`; over ℂ only, since no real `c` has
`c² = -1`. -/
structure UnitCalc (I : Interp 𝕜) (P : PowerExt I) : Prop where
  trig : ∀ c, c ^ 2 = -1 → ∀ y, I.cos (-c * y) = I.fn .cosh y ∧ I.sin (-c * y) = -c * I.fn .sinh y
  root : ∀ b c, c ^ 2 = -1 → I.lt 0 (b ^ 2) → (I.rootDefined (-c * b⁻¹) 2 ∧
    I.root (-c * b⁻¹) 2 ≠ 0) ∧ I.rootDefined (-c * (b⁻¹ * I.pi⁻¹)) 2 ∧
    I.root I.pi 2 * I.root (-c * (b⁻¹ * I.pi⁻¹)) 2 = I.root (-c * b⁻¹) 2 ∧
    P.powDefined (-c * b⁻¹) (3 * 2⁻¹)

theorem UnitCalc.complex (E : Ext ℂ) :
    UnitCalc (Interp.complex.withExt E) (PowerExt.complexWith E) where
  trig _ := complex_unit_functions
  root b c hc hb := by
    obtain ⟨-, h1, h2⟩ := hb
    have h := complex_unit_mem hc ⟨h1, h2⟩
    have h3 := complex_sqrt_pi_mul h
    rw [mul_assoc] at h3
    have h0 := complex_sqrt_re h
    exact ⟨⟨⟨(intValue?_eq _ _).2 (by norm_num), .inl h⟩, fun e => by
      have e : FnC.sqrt (-c * b⁻¹) = 0 := e
      rw [e] at h0
      exact lt_irrefl _ h0⟩, ⟨(intValue?_eq _ _).2 (by norm_num), .inl h3.1⟩, h3.2, .inl h⟩

end OSR.Toolkit
