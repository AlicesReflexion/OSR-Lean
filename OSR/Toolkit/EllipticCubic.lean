module

public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.EllipticPiQuartic
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Elliptic integrals of a cubic `f = a + b x³`, over ℝ and ℂ

With `a r³ = b s³`, `y = r x`, and `ρ = ±√3`, the amplitude is `arcsin w` for
`w = ((1 - ρ) s + y)/P` with `P = (1 + ρ) s + y`.  Then `1 - w² = 4 √3 X` with
`X = ± s (s + y)/P²`, and `1 - m w² = 4 (2 + ρ) Y` with `Y = (s² - s y + y²)/P²` and
`m = -7 - 4 ρ`.  The factor `(s + y) √Y/(√f √X)` of the results has a constant square. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop} {t : 𝕜}

/-- A differentiable function whose square is constant near `t` has derivative zero there. -/
theorem hasDerivAt_zero_of_sq_const {K : 𝕜 → 𝕜} {C : 𝕜} (h2 : (2 : 𝕜) ≠ 0) (hK : DifferentiableAt 𝕜 K t)
    (h : ∀ᶠ v in 𝓝 t, K v ^ 2 = C) (h0 : K t ≠ 0) : HasDerivAt K 0 t := by
  have h1 := (hK.hasDerivAt.fun_pow 2).unique ((hasDerivAt_const t C).congr_of_eventuallyEq h)
  have h3 : deriv K t = 0 := by simpa [h0, h2] using h1
  exact h3 ▸ hK.hasDerivAt

/-- The constants: `σ = ±1`, `ρ = σ √3`, `q = 3^(1/4)`, `T = √(2 + ρ)`,
`T' = √(2 - ρ)`. -/
structure CubicConstants (I : Interp 𝕜) (σ ρ q T T' : 𝕜) : Prop where
  two : (2 : 𝕜) ≠ 0
  sign : σ ^ 2 = 1
  rho : ρ = σ * q ^ 2
  three : q ^ 4 = 3
  q_ne : q ≠ 0
  T_ne : T ≠ 0
  T_sq : T ^ 2 = 2 + ρ
  conj : T' * T = 1
  def3 : I.rootDefined 3 2
  defT : I.rootDefined (2 + ρ) 2
  defT' : I.rootDefined (2 - ρ) 2
  rootA : ∀ u, RootOK I u → RootOK I (4 * q ^ 2 * u) ∧ I.root (4 * q ^ 2 * u) 2 = 2 * q * I.root u 2
  rootB : ∀ u, RootOK I u → RootOK I (4 * (2 + ρ) * u) ∧ I.root (4 * (2 + ρ) * u) 2 = 2 * T * I.root u 2

/-- The radicands have roots at `v`, for `f v = a + b v³`. -/
structure CubicOK (I : Interp 𝕜) (σ ρ r s : 𝕜) (f : 𝕜 → 𝕜) (v : 𝕜) : Prop where
  f : RootOK I (f v)
  P : (1 + ρ) * s + r * v ≠ 0
  Y : RootOK I ((s ^ 2 - r * s * v + r ^ 2 * v ^ 2) * (((1 + ρ) * s + r * v) ^ 2)⁻¹)
  X : RootOK I (σ * s * (s + r * v) * (((1 + ρ) * s + r * v) ^ 2)⁻¹)

section
variable {σ ρ q T T' r s a b c d m : 𝕜} {f : 𝕜 → 𝕜}

theorem CubicConstants.rho_sq (K : CubicConstants I σ ρ q T T') : ρ ^ 2 = 3 := by
  rw [K.rho]; linear_combination K.three + q ^ 4 * K.sign

theorem CubicConstants.one_sub (K : CubicConstants I σ ρ q T T') {v : 𝕜} (hP : (1 + ρ) * s + r * v ≠ 0) :
    1 - (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹) ^ 2 =
      4 * q ^ 2 * (σ * s * (s + r * v) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) := by
  obtain ⟨p, hp⟩ : ∃ p, p = (1 + ρ) * s + r * v := ⟨_, rfl⟩
  rw [← hp] at hP ⊢
  field_simp
  linear_combination (p + (1 + ρ) * s + r * v) * hp + 4 * s * (s + r * v) * K.rho

theorem CubicConstants.one_sub_mul (K : CubicConstants I σ ρ q T T') (hm : m = -7 - 4 * ρ) {v : 𝕜}
    (hP : (1 + ρ) * s + r * v ≠ 0) :
    1 - m * (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹) ^ 2 =
      4 * (2 + ρ) * ((s ^ 2 - r * s * v + r ^ 2 * v ^ 2) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) := by
  obtain ⟨p, hp⟩ : ∃ p, p = (1 + ρ) * s + r * v := ⟨_, rfl⟩
  rw [← hp] at hP ⊢
  subst hm
  field_simp
  linear_combination (p + (1 + ρ) * s + r * v) * hp + (4 * s ^ 2 * ρ - 8 * s * r * v) * K.rho_sq

/-- The amplitude: it is in the domains, and the two roots at it. -/
theorem cubic_amplitude (K : CubicConstants I σ ρ q T T') (hm : m = -7 - 4 * ρ)
    (h : ∀ᶠ v in 𝓝 t, CubicOK I σ ρ r s f v) :
    (∀ᶠ v in 𝓝 t, RootOK I (1 - (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹) ^ 2)) ∧
      (∀ᶠ v in 𝓝 t, RootOK I (1 - m * (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹) ^ 2)) ∧
      HasDerivAt (fun v => ((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹)
        (2 * ρ * s * r * (((1 + ρ) * s + r * t) ^ 2)⁻¹) t := by
  refine ⟨h.mono fun v hv => ?_, h.mono fun v hv => ?_, ?_⟩
  · rw [K.one_sub hv.P]; exact (K.rootA _ hv.X).1
  · rw [K.one_sub_mul hm hv.P]; exact (K.rootB _ hv.Y).1
  · have hP := h.self_of_nhds.P
    have hl : ∀ c, HasDerivAt (fun v => c + r * v) r t := fun c => by
      simpa using ((hasDerivAt_id' t).const_mul r).const_add c
    refine ((hl _).fun_mul ((hl _).fun_inv hP)).congr_deriv ?_
    field_simp
    ring

/-- The factor of the results is locally constant. -/
theorem cubic_factor (R : EllipticRoot I P) (K : CubicConstants I σ ρ q T T')
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (s0 : s ≠ 0) (a0 : a ≠ 0) (hfd : DifferentiableAt 𝕜 f t)
    (hf : ∀ v, f v * s ^ 3 = a * ((s + r * v) * (s ^ 2 - r * s * v + r ^ 2 * v ^ 2)))
    (h : ∀ᶠ v in 𝓝 t, CubicOK I σ ρ r s f v) :
    HasDerivAt (fun v => (s + r * v) *
      I.root ((s ^ 2 - r * s * v + r ^ 2 * v ^ 2) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) 2 *
      (I.root (f v) 2 * I.root (σ * s * (s + r * v) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) 2)⁻¹) 0 t := by
  have h0 := h.self_of_nhds
  have hu : ∀ v, CubicOK I σ ρ r s f v → s + r * v ≠ 0 := fun v hv h1 => hv.X.2 (by rw [h1]; ring)
  have hP2 := pow_ne_zero 2 h0.P
  have d1 := (Rt _ h0.Y.1 h0.Y.2).differentiableAt.comp t (f := fun v =>
    (s ^ 2 - r * s * v + r ^ 2 * v ^ 2) * (((1 + ρ) * s + r * v) ^ 2)⁻¹)
    ((by fun_prop : DifferentiableAt 𝕜 (fun v => s ^ 2 - r * s * v + r ^ 2 * v ^ 2) t).fun_mul
      (DifferentiableAt.fun_inv (by fun_prop) hP2))
  have d2 := (Rt _ h0.X.1 h0.X.2).differentiableAt.comp t (f := fun v =>
    σ * s * (s + r * v) * (((1 + ρ) * s + r * v) ^ 2)⁻¹)
    ((by fun_prop : DifferentiableAt 𝕜 (fun v => σ * s * (s + r * v)) t).fun_mul
      (DifferentiableAt.fun_inv (by fun_prop) hP2))
  have d3 := (Rt _ h0.f.1 h0.f.2).differentiableAt.comp t (f := f) hfd
  have n1 := h0.Y.ne R
  have n2 := h0.X.ne R
  have n3 := h0.f.ne R
  refine hasDerivAt_zero_of_sq_const (C := σ * s ^ 2 * a⁻¹) K.two
    (((by fun_prop : DifferentiableAt 𝕜 (fun v => s + r * v) t).fun_mul d1).fun_mul
      ((d3.fun_mul d2).fun_inv (mul_ne_zero n3 n2))) (h.mono fun v hv => ?_)
    (mul_ne_zero (mul_ne_zero (hu t h0) n1) (inv_ne_zero (mul_ne_zero n3 n2)))
  have hY := hv.Y.2
  have u0 := hu v hv
  have hP := hv.P
  have hQ : s ^ 2 - r * s * v + r ^ 2 * v ^ 2 ≠ 0 := left_ne_zero_of_mul hY
  have hσ : σ ≠ 0 := fun h => by simpa [h] using K.sign
  have hfv : f v = a * ((s + r * v) * (s ^ 2 - r * s * v + r ^ 2 * v ^ 2)) * (s ^ 3)⁻¹ := by
    rw [← hf]; field_simp
  rw [mul_pow, mul_pow, inv_pow, mul_pow, R.sq _ hv.Y.1, R.sq _ hv.f.1, R.sq _ hv.X.1, hfv]
  generalize s ^ 2 - r * s * v + r ^ 2 * v ^ 2 = Q at hQ ⊢
  generalize s + r * v = u at u0 ⊢
  field_simp
  linear_combination -K.sign

/-- `EllipticF` at the amplitude of a cubic, times its factor. -/
theorem cubic_F (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P) (K : CubicConstants I σ ρ q T T')
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (hm : m = -7 - 4 * ρ) (s0 : s ≠ 0) (a0 : a ≠ 0) (hfd : DifferentiableAt 𝕜 f t)
    (hf : ∀ v, f v * s ^ 3 = a * ((s + r * v) * (s ^ 2 - r * s * v + r ^ 2 * v ^ 2)))
    (h : ∀ᶠ v in 𝓝 t, CubicOK I σ ρ r s f v) :
    (∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹)) ∧
      (∀ᶠ v in 𝓝 t, DF (I.fn .arcsin (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹)) m) ∧
      HasDerivAt (fun v => (s + r * v) *
        I.root ((s ^ 2 - r * s * v + r ^ 2 * v ^ 2) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) 2 *
        (I.root (f v) 2 * I.root (σ * s * (s + r * v) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) 2)⁻¹ *
          F (I.fn .arcsin (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹)) m)
        (q * r * (2 * T)⁻¹ * (I.root (f t) 2)⁻¹) t := by
  obtain ⟨g1, g2, g3⟩ := cubic_amplitude K hm h
  obtain ⟨e1, e2, e3⟩ := C.arcsinF g1 g2 g3
  refine ⟨e1, e2, ((cubic_factor R K Rt s0 a0 hfd hf h).fun_mul e3).congr_deriv ?_⟩
  have h0 := h.self_of_nhds
  have hP := h0.P
  have u0 : s + r * t ≠ 0 := fun h1 => h0.X.2 (by rw [h1]; ring)
  have n1 := h0.Y.ne R
  have n2 := h0.X.ne R
  have n3 := h0.f.ne R
  have hX := R.sq _ h0.X.1
  have hq := K.q_ne
  have hT := K.T_ne
  have h2 := K.two
  have hσ : σ ≠ 0 := fun h => by simpa [h] using K.sign
  rw [K.one_sub hP, K.one_sub_mul hm hP, (K.rootA _ h0.X).2, (K.rootB _ h0.Y).2, K.rho]
  rw [K.rho] at hP hX n1 n2
  generalize I.root ((s ^ 2 - r * s * t + r ^ 2 * t ^ 2) * _) 2 = y at n1 ⊢
  generalize I.root (σ * s * (s + r * t) * _) 2 = z at n2 hX ⊢
  generalize I.root (f t) 2 = w at n3 ⊢
  generalize (1 + σ * q ^ 2) * s + r * t = p at hP hX ⊢
  have hX' : z ^ 2 * p ^ 2 = σ * s * (s + r * t) := by rw [hX]; field_simp
  field_simp
  linear_combination -q * r * hX'

/-- `EllipticE` at the amplitude of a cubic, times its factor. -/
theorem cubic_E (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P) (K : CubicConstants I σ ρ q T T')
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (hm : m = -7 - 4 * ρ) (s0 : s ≠ 0) (a0 : a ≠ 0) (hfd : DifferentiableAt 𝕜 f t)
    (hf : ∀ v, f v * s ^ 3 = a * ((s + r * v) * (s ^ 2 - r * s * v + r ^ 2 * v ^ 2)))
    (h : ∀ᶠ v in 𝓝 t, CubicOK I σ ρ r s f v) :
    (∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹)) ∧
      (∀ᶠ v in 𝓝 t, DE (I.fn .arcsin (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹)) m) ∧
      HasDerivAt (fun v => (s + r * v) *
        I.root ((s ^ 2 - r * s * v + r ^ 2 * v ^ 2) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) 2 *
        (I.root (f v) 2 * I.root (σ * s * (s + r * v) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) 2)⁻¹ *
          E (I.fn .arcsin (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹)) m)
        (2 * T * q * r * (s ^ 2 - r * s * t + r ^ 2 * t ^ 2) * (((1 + ρ) * s + r * t) ^ 2)⁻¹ *
          (I.root (f t) 2)⁻¹) t := by
  obtain ⟨g1, g2, g3⟩ := cubic_amplitude K hm h
  obtain ⟨e1, e2, e3⟩ := C.arcsinE g1 g2 g3
  refine ⟨e1, e2, ((cubic_factor R K Rt s0 a0 hfd hf h).fun_mul e3).congr_deriv ?_⟩
  have h0 := h.self_of_nhds
  have hP := h0.P
  have n2 := h0.X.ne R
  have n3 := h0.f.ne R
  have hX := R.sq _ h0.X.1
  have hY := R.sq _ h0.Y.1
  have hq := K.q_ne
  have h2 := K.two
  rw [K.one_sub hP, K.one_sub_mul hm hP, (K.rootA _ h0.X).2, (K.rootB _ h0.Y).2, K.rho]
  rw [K.rho] at hP hX hY n2
  generalize I.root ((s ^ 2 - r * s * t + r ^ 2 * t ^ 2) * _) 2 = y at hY ⊢
  generalize I.root (σ * s * (s + r * t) * _) 2 = z at n2 hX ⊢
  generalize I.root (f t) 2 = w at n3 ⊢
  generalize (1 + σ * q ^ 2) * s + r * t = p at hP hX hY ⊢
  have hX' : z ^ 2 * p ^ 2 = σ * s * (s + r * t) := by rw [hX]; field_simp
  have hY' : y ^ 2 * p ^ 2 = s ^ 2 - r * s * t + r ^ 2 * t ^ 2 := by rw [hY]; field_simp
  rw [← hY']
  field_simp
  linear_combination -2 * q * r * T * y ^ 2 * hX'

/-- The rational term of the results in `EllipticE`: `√f/P`. -/
theorem cubic_rational (R : EllipticRoot I P) (K : CubicConstants I σ ρ q T T')
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (r0 : r ≠ 0) (s0 : s ≠ 0) (a0 : a ≠ 0) (hb : a * r ^ 3 = b * s ^ 3)
    (h0 : RootOK I (a + b * t ^ 3)) (hP : (1 + ρ) * s + r * t ≠ 0) :
    HasDerivAt (fun v => 2 * s ^ 3 * (a * r)⁻¹ * (I.root (a + b * v ^ 3) 2 * ((1 + ρ) * s + r * v)⁻¹))
      ((((1 - ρ) * s + r * t) + 2 * ρ * s * (s ^ 2 - r * s * t + r ^ 2 * t ^ 2) *
        (((1 + ρ) * s + r * t) ^ 2)⁻¹) * (I.root (a + b * t ^ 3) 2)⁻¹) t := by
  have hl : HasDerivAt (fun v => (1 + ρ) * s + r * v) r t := by
    simpa using ((hasDerivAt_id' t).const_mul r).const_add ((1 + ρ) * s)
  have hc : HasDerivAt (fun v => a + b * v ^ 3) (b * (3 * t ^ 2)) t := by
    simpa using (((hasDerivAt_id' t).fun_pow 3).const_mul b).const_add a
  refine ((((Rt _ h0.1 h0.2).comp t hc).fun_mul (hl.fun_inv hP)).const_mul _).congr_deriv ?_
  have n3 := h0.ne R
  have hw := R.sq _ h0.1
  have h2 := K.two
  have hb' : b = a * r ^ 3 * (s ^ 3)⁻¹ := by rw [hb]; field_simp
  simp only [Function.comp_apply]
  generalize I.root (a + b * t ^ 3) 2 = w at n3 hw ⊢
  subst hb'
  have hw' : w ^ 2 * s ^ 3 = a * (s ^ 3 + r ^ 3 * t ^ 3) := by rw [hw]; field_simp
  obtain ⟨p, hp⟩ : ∃ p, p = (1 + ρ) * s + r * t := ⟨_, rfl⟩
  rw [← hp] at hP ⊢
  field_simp
  linear_combination (-2 : 𝕜) * hw' + (3 * a * r ^ 2 * t ^ 2 - a * ((1 - ρ) * s + r * t) *
    (p + (1 + ρ) * s + r * t)) * hp + a * s ^ 2 * ((1 + ρ) * s + r * t) * K.rho_sq

/-- The results in `EllipticE`, for `(c + d x)/√f` with `r = (1 - ρ) s d/c`. -/
theorem cubic_E_sum (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P) (K : CubicConstants I σ ρ q T T')
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (hm : m = -7 - 4 * ρ) (r0 : r ≠ 0) (s0 : s ≠ 0) (a0 : a ≠ 0) (hb : a * r ^ 3 = b * s ^ 3)
    (hc : c * r = (1 - ρ) * s * d) (h : ∀ᶠ v in 𝓝 t, CubicOK I σ ρ r s (fun v => a + b * v ^ 3) v) :
    (∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹)) ∧
      (∀ᶠ v in 𝓝 t, DE (I.fn .arcsin (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹)) m) ∧
      HasDerivAt (fun v => d * r⁻¹ * (2 * s ^ 3 * (a * r)⁻¹ *
          (I.root (a + b * v ^ 3) 2 * ((1 + ρ) * s + r * v)⁻¹)) +
        -(σ * q * T' * d * s * (r ^ 2)⁻¹) * ((s + r * v) *
          I.root ((s ^ 2 - r * s * v + r ^ 2 * v ^ 2) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) 2 *
          (I.root (a + b * v ^ 3) 2 * I.root (σ * s * (s + r * v) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) 2)⁻¹ *
            E (I.fn .arcsin (((1 - ρ) * s + r * v) * ((1 + ρ) * s + r * v)⁻¹)) m))
        ((c + d * t) * (I.root (a + b * t ^ 3) 2)⁻¹) t := by
  obtain ⟨e1, e2, e3⟩ := cubic_E C R K Rt hm s0 a0 (by fun_prop)
    (fun v => by linear_combination -(v ^ 3) * hb) h
  have h0 := h.self_of_nhds
  refine ⟨e1, e2, (((cubic_rational R K Rt r0 s0 a0 hb h0.f h0.P).const_mul (d * r⁻¹)).fun_add
    (e3.const_mul _)).congr_deriv ?_⟩
  have hc' : c = (1 - ρ) * s * d * r⁻¹ := by rw [← hc]; field_simp
  have n3 := h0.f.ne R
  generalize ((1 + ρ) * s + r * t) ^ 2 = p
  generalize I.root (a + b * t ^ 3) 2 = w at n3 ⊢
  rw [hc', K.rho]
  field_simp
  linear_combination (-2 * σ * q ^ 2 * s * d * (s ^ 2 - r * s * t + r ^ 2 * t ^ 2) * p⁻¹) * K.conj

end

/-! ### The constants and the radicands in each domain -/

/-- The constants, from the positivity of `√3` and `2 ± √3`. -/
theorem CubicConstants.of (R : EllipticRoot I P) (S : PosCalc I) {σ : 𝕜} (hσ : σ ^ 2 = 1)
    (h3 : I.lt 0 3) (h4 : I.lt 0 4) (r4 : I.root 4 2 = 2) (hr : I.lt 0 (I.root 3 2))
    (hT : I.lt 0 (2 + σ * I.root 3 2)) (hT' : I.lt 0 (2 - σ * I.root 3 2)) :
    CubicConstants I σ (σ * I.root 3 2) (P.pow 3 4⁻¹) (I.root (2 + σ * I.root 3 2) 2)
      (I.root (2 - σ * I.root 3 2) 2) := by
  obtain ⟨d3, n3⟩ := R.pos _ h3
  obtain ⟨dr, nr⟩ := R.pos _ hr
  obtain ⟨dT, nT⟩ := R.pos _ hT
  have hq := R.root_sq _ d3 n3
  have q0 : P.pow 3 4⁻¹ ≠ 0 := fun h => nr (by rw [hq, h]; ring)
  have key : ∀ c u : 𝕜, I.lt 0 c → RootOK I u →
      RootOK I (4 * c * u) ∧ I.root (4 * c * u) 2 = 2 * I.root c 2 * I.root u 2 := fun c u hc hu => by
    obtain ⟨h1, h2⟩ := RootOK.mul R S hc hu
    obtain ⟨h5, h6⟩ := RootOK.mul R S h4 h1
    rw [mul_assoc]
    exact ⟨h5, by rw [h6, h2, r4, mul_assoc]⟩
  refine ⟨R.two_ne, hσ, by rw [hq], ?_, q0, R.root_ne dT nT, R.sq _ dT, ?_, d3, dT,
    (R.pos _ hT').1, fun u hu => ?_,
    fun u hu => key _ u hT hu⟩
  · rw [show P.pow 3 4⁻¹ ^ 4 = (P.pow 3 4⁻¹ ^ 2) ^ 2 by ring, ← hq, R.sq _ d3]
  · have h : (2 - σ * I.root 3 2) * (2 + σ * I.root 3 2) = 1 := by
      linear_combination -(I.root 3 2) ^ 2 * hσ - R.sq _ d3
    have := (R.mul _ (2 + σ * I.root 3 2) hT' (by rw [h]; exact (R.pos _ R.one_pos).1)).2
    rw [← this, h, R.root_one]
  · have := key _ u hr hu
    rw [R.quarter _ d3 n3] at this
    rwa [← hq]

theorem CubicConstants.real {σ : ℝ} (E : Ext ℝ) (hσ : σ = 1 ∨ σ = -1) :
    CubicConstants (Interp.real.withExt E) σ (σ * (Interp.real.withExt E).root 3 2)
      ((PowerExt.realWith E).pow 3 4⁻¹)
      ((Interp.real.withExt E).root (2 + σ * (Interp.real.withExt E).root 3 2) 2)
      ((Interp.real.withExt E).root (2 - σ * (Interp.real.withExt E).root 3 2) 2) := by
  have hr : ∀ u : ℝ, (Interp.real.withExt E).root u 2 = √u := fun u => by
    simp [Interp.real, Interp.withExt]
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 < √(3 : ℝ) := by positivity
  have hlt : √3 < 2 := by nlinarith
  refine CubicConstants.of (EllipticRoot.real E) (PosCalc.real E)
    (by rcases hσ with rfl | rfl <;> norm_num) (show (0 : ℝ) < 3 by norm_num)
    (show (0 : ℝ) < 4 by norm_num) ?_ ?_ ?_ ?_
  · rw [hr, show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  · rw [hr]; exact hp
  · rw [hr]
    change 0 < 2 + σ * √3
    rcases hσ with rfl | rfl <;> linarith
  · rw [hr]
    change 0 < 2 - σ * √3
    rcases hσ with rfl | rfl <;> linarith

theorem sqrt_three_complex (E : Ext ℂ) : (Interp.complex.withExt E).root 3 2 = ((√3 : ℝ) : ℂ) := by
  have h : (Interp.complex.withExt E).root 3 2 = FnC.sqrt 3 := by
    simp [Interp.complex, Interp.withExt]
  rw [h]
  refine sqrt_eq (by rw [Complex.ofReal_re]; positivity) ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem CubicConstants.complex {σ : ℂ} (E : Ext ℂ) (hσ : σ = 1 ∨ σ = -1) :
    CubicConstants (Interp.complex.withExt E) σ (σ * (Interp.complex.withExt E).root 3 2)
      ((PowerExt.complexWith E).pow 3 4⁻¹)
      ((Interp.complex.withExt E).root (2 + σ * (Interp.complex.withExt E).root 3 2) 2)
      ((Interp.complex.withExt E).root (2 - σ * (Interp.complex.withExt E).root 3 2) 2) := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 < √(3 : ℝ) := by positivity
  have hlt : √3 < 2 := by nlinarith
  have hr : ∀ u : ℝ, 0 < u → (Interp.complex.withExt E).lt 0 (u : ℂ) := fun u hu =>
    ⟨rfl, Complex.ofReal_im u, by simpa using hu⟩
  refine CubicConstants.of (EllipticRoot.complex E) (PosCalc.complex E)
    (by rcases hσ with rfl | rfl <;> norm_num) (by simpa using hr 3 (by norm_num))
    (by simpa using hr 4 (by norm_num)) ?_ ?_ ?_ ?_
  · have h : (Interp.complex.withExt E).root 4 2 = FnC.sqrt 4 := by
      simp [Interp.complex, Interp.withExt]
    rw [h]
    exact sqrt_eq (by norm_num) (by norm_num)
  · rw [sqrt_three_complex]; exact hr _ hp
  · rw [sqrt_three_complex]
    rcases hσ with rfl | rfl
    · simpa using hr (2 + √3) (by linarith)
    · simpa using hr (2 + -√3) (by linarith)
  · rw [sqrt_three_complex]
    rcases hσ with rfl | rfl
    · simpa using hr (2 - √3) (by linarith)
    · simpa using hr (2 + √3) (by linarith)

/-- Over ℝ the radicands are positive where `f` is, if `σ` is the sign of `a`. -/
theorem CubicOK.real {E : Ext ℝ} {σ a r s v : ℝ} {f : ℝ → ℝ} (hσ : σ = 1 ∨ σ = -1) (s0 : s ≠ 0)
    (ha : 0 < σ * a) (hf : f v * s ^ 3 = a * ((s + r * v) * (s ^ 2 - r * s * v + r ^ 2 * v ^ 2)))
    (h : 0 < f v) : CubicOK (Interp.real.withExt E) σ (σ * (Interp.real.withExt E).root 3 2) r s f v := by
  have hr : (Interp.real.withExt E).root 3 2 = √3 := by
    simp [Interp.real, Interp.withExt]
  rw [hr]
  have hR := EllipticRoot.real E
  have hs := pow_pos (sq_pos_of_ne_zero s0) 2
  have hsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : 0 < σ * a * (σ * s * (s + r * v)) * (s ^ 2 - r * s * v + r ^ 2 * v ^ 2) := by
    have := mul_pos h hs
    linear_combination this + s * hf - a * s * (s + r * v) * (s ^ 2 - r * s * v + r ^ 2 * v ^ 2) * hsq
  have hQ : 0 < s ^ 2 - r * s * v + r ^ 2 * v ^ 2 := by
    nlinarith [sq_nonneg (s - 2 * (r * v)), sq_pos_of_ne_zero s0]
  have hX : 0 < σ * s * (s + r * v) := by
    by_contra hn
    nlinarith [mul_nonneg (mul_nonneg ha.le (neg_nonneg.2 (not_lt.1 hn))) hQ.le]
  have h3 : 0 < √(3 : ℝ) := by positivity
  have hP : (1 + σ * √3) * s + r * v ≠ 0 := fun h0 => by
    have : σ * s * (s + r * v) + σ ^ 2 * √3 * s ^ 2 = 0 := by linear_combination σ * s * h0
    rw [hsq] at this
    nlinarith [mul_pos h3 (sq_pos_of_ne_zero s0)]
  have hP2 : 0 < (((1 + σ * √3) * s + r * v) ^ 2)⁻¹ := by positivity
  exact ⟨RootOK.of_pos hR h, hP, RootOK.of_pos hR (mul_pos hQ hP2), RootOK.of_pos hR (mul_pos hX hP2)⟩

/-- Over ℝ a nonzero radicand is positive. -/
theorem real_pos_of_rootOK {E : Ext ℝ} {u : ℝ} (h : RootOK (Interp.real.withExt E) u) : 0 < u :=
  lt_of_le_of_ne (by simpa [Interp.real, Interp.withExt, intValue?_two_real] using h.1) h.2.symm

theorem rootOK_of_slit {E : Ext ℂ} {u : ℂ} (h : u ∈ Complex.slitPlane) :
    RootOK (Interp.complex.withExt E) u :=
  ⟨⟨intValue?_two_complex, .inl h⟩, Complex.slitPlane_ne_zero h⟩

/-! ### The cuts over ℂ -/

/-- The two radicands of the results vary away from the zero of the denominator. -/
theorem cubic_cuts {σ ρ r s : ℂ} (hσ : σ ≠ 0) (hρ : ρ ^ 2 = 3) (r0 : r ≠ 0) (s0 : s ≠ 0) (t : ℂ) :
    ∀ᶠ w in 𝓝[≠] t, (∀ᶠ v in 𝓝 w, (1 + ρ) * s + r * v ≠ 0) ∧
      Varies w (fun v => (s ^ 2 - r * s * v + r ^ 2 * v ^ 2) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) ∧
      Varies w (fun v => σ * s * (s + r * v) * (((1 + ρ) * s + r * v) ^ 2)⁻¹) := by
  have h1 : 1 + ρ ≠ 0 := fun h => by
    have : (2 : ℂ) = 0 := by linear_combination (ρ - 1) * h - hρ
    norm_num at this
  have h2 : ρ - 1 ≠ 0 := fun h => by
    have : (2 : ℂ) = 0 := by linear_combination (ρ + 1) * h - hρ
    norm_num at this
  have h3 : 3 + ρ ≠ 0 := fun h => by
    have : (6 : ℂ) = 0 := by linear_combination (3 - ρ) * h + hρ
    norm_num at this
  filter_upwards [entire_ne (D := fun v => (1 + ρ) * s + r * v) (by fun_prop) (by simp [h1, s0]) t] with w hw
  have hP : ∀ᶠ v in 𝓝 w, (1 + ρ) * s + r * v ≠ 0 :=
    (by fun_prop : ContinuousAt (fun v => (1 + ρ) * s + r * v) w).eventually_ne hw
  have hl : ∀ v, HasDerivAt (fun v => (1 + ρ) * s + r * v) r v := fun v => by
    simpa using ((hasDerivAt_id' v).const_mul r).const_add ((1 + ρ) * s)
  refine ⟨hP, ⟨fun v => r * s * (-(3 + ρ) * s + (3 + 2 * ρ) * r * v) * (((1 + ρ) * s + r * v) ^ 3)⁻¹, ?_⟩,
    ⟨fun v => σ * s * r * ((ρ - 1) * s - r * v) * (((1 + ρ) * s + r * v) ^ 3)⁻¹, ?_⟩⟩
  · filter_upwards [hP.filter_mono nhdsWithin_le_nhds, entire_ne (D := fun v =>
      -(3 + ρ) * s + (3 + 2 * ρ) * r * v) (by fun_prop) (by simp [h3, s0, -neg_add_rev]) w] with v p1 p2
    refine ⟨?_, mul_ne_zero (mul_ne_zero (mul_ne_zero r0 s0) p2) (inv_ne_zero (pow_ne_zero 3 p1))⟩
    have hN : HasDerivAt (fun v => s ^ 2 - r * s * v + r ^ 2 * v ^ 2) (-(r * s) + r ^ 2 * (2 * v)) v := by
      simpa using (((hasDerivAt_id' v).const_mul (r * s)).const_sub (s ^ 2)).fun_add
        (((hasDerivAt_id' v).fun_pow 2).const_mul (r ^ 2))
    refine (hN.fun_mul (((hl v).fun_pow 2).fun_inv (pow_ne_zero 2 p1))).congr_deriv ?_
    obtain ⟨p, hp⟩ : ∃ p, p = (1 + ρ) * s + r * v := ⟨_, rfl⟩
    rw [← hp] at p1 ⊢
    field_simp
    rw [hp]
    push_cast
    ring
  · filter_upwards [hP.filter_mono nhdsWithin_le_nhds, entire_ne (D := fun v => (ρ - 1) * s - r * v)
      (by fun_prop) (by simp [h2, s0]) w] with v p1 p2
    refine ⟨?_, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hσ s0) r0) p2)
      (inv_ne_zero (pow_ne_zero 3 p1))⟩
    have hN : HasDerivAt (fun v => σ * s * (s + r * v)) (σ * s * r) v := by
      simpa using (((hasDerivAt_id' v).const_mul r).const_add s).const_mul (σ * s)
    refine (hN.fun_mul (((hl v).fun_pow 2).fun_inv (pow_ne_zero 2 p1))).congr_deriv ?_
    obtain ⟨p, hp⟩ : ∃ p, p = (1 + ρ) * s + r * v := ⟨_, rfl⟩
    rw [← hp] at p1 ⊢
    field_simp
    rw [hp]
    push_cast
    ring

end OSR.Toolkit
