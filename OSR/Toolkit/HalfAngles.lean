module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Half angles of `arccosh`, `arccos`, and `arcsin` of `c + d x²` with `c = ±1`

For `θ = arccosh (1 + d x²)` and `p = sinh (θ/2)`, `q = cosh (θ/2)`: `2 p² = d x²`, so `p/x` has
derivative 0, and `θ' = d x / (p q)`.  The other functions are alike, and `HalfArc` has the common
part.  `HalfArc.int_root` and its siblings are the integrals of `√u`, `1/√u`, `u^(-3/2)`, `1/u`, and
`1/u²` for `u = a + b θ`; `erf_pair`, `fresnel_pair`, `ci_pair`, and `chi_pair` are the derivatives
of the special functions in them. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The laws of the functions, inverse functions, and square roots these integrals use. -/
structure HalfCalc (I : Interp 𝕜) (P : PowerExt I) : Prop where
  fn : FunCalc I
  pos : PosCalc I
  sign : SignCalc I
  inv : InvCalc I
  val : InvValues I
  ch : CoshCalc I
  chv : CoshValues I
  /-- A radicand with a nonzero derivative is not zero where its root is defined all around. -/
  radicand_ne : ∀ (f f' : 𝕜 → 𝕜) (t : 𝕜), (∀ᶠ v in 𝓝 t, HasDerivAt f (f' v) v) →
    (∀ᶠ v in 𝓝 t, I.rootDefined (f v) 2) → f' t ≠ 0 → f t ≠ 0
  neg_one : ¬ I.fnDefined .arccosh (-1)
  pi_pos : I.lt 0 I.pi
  lt_ne : ∀ c, I.lt 0 c → c ≠ 0
  root_pos : ∀ c, I.lt 0 c → I.rootDefined c 2 ∧ I.root c 2 ≠ 0
  root_mul : ∀ c u, I.lt 0 c → I.lt 0 u → I.root (c * u) 2 = I.root c 2 * I.root u 2
  not_int : ∀ n : ℤ, (3 * 2⁻¹ : 𝕜) ≠ n
  three_half : ∀ u, P.powDefined u (3 * 2⁻¹) →
    I.rootDefined u 2 ∧ P.pow u (3 * 2⁻¹) = u * I.root u 2
  three_half_pos : ∀ c, I.lt 0 c → P.powDefined c (3 * 2⁻¹)
  arccosh_half : ∀ u, I.fnDefined .arccosh u →
    I.root (-1 + u) 2 = I.root 2 2 * I.fn .sinh (I.fn .arccosh u * 2⁻¹) ∧
      I.root (1 + u) 2 = I.root 2 2 * I.fn .cosh (I.fn .arccosh u * 2⁻¹)
  arccos_half : ∀ u, I.fnDefined .arccos u →
    I.rootDefined (1 - u) 2 ∧ I.rootDefined (1 + u) 2 ∧
    I.root (1 - u) 2 = I.root 2 2 * I.sin (I.fn .arccos u * 2⁻¹) ∧
      I.root (1 + u) 2 = I.root 2 2 * I.cos (I.fn .arccos u * 2⁻¹)

theorem three_half_ne_int {K : Type} [Field K] [CharZero K] (n : ℤ) : (3 * 2⁻¹ : K) ≠ n := by
  intro h
  have h1 : (3 : K) = ((2 * n : ℤ) : K) := by push_cast; rw [← h]; field_simp
  have h2 : (3 : ℤ) = 2 * n := by exact_mod_cast h1
  omega

theorem HalfCalc.real (E : Ext ℝ) :
    HalfCalc (Interp.real.withExt E) (PowerExt.realWith E) where
  fn := FunCalc.realWith E
  pos := PosCalc.real E
  sign := SignCalc.real E
  inv := ⟨InvCalc.real.root_sq, InvCalc.real.root, InvCalc.real.root_nhds, InvCalc.real.arctanh_ne,
    InvCalc.real.arctanh, InvCalc.real.arctanh_nhds, InvCalc.real.arcsinh_root,
    InvCalc.real.arcsinh, InvCalc.real.arcsinh_nhds, InvCalc.real.arccos_iff,
    InvCalc.real.arcsin_root, InvCalc.real.arcsin, InvCalc.real.arccos, InvCalc.real.arcsin_nhds,
    InvCalc.real.arcsin_ne⟩
  val := ⟨InvValues.real.sin_arcsin, InvValues.real.cos_arcsin, InvValues.real.cos_arccos,
    InvValues.real.sin_arccos, InvValues.real.sinh_arcsinh, InvValues.real.cosh_arcsinh,
    InvValues.real.arctanh_ln⟩
  ch := ⟨CoshCalc.real.zero, CoshCalc.real.root, CoshCalc.real.arccosh, CoshCalc.real.nhds,
    CoshCalc.real.ne⟩
  chv := ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩
  radicand_ne f f' t hf h h0 e := by
    have h2 : IsLocalMin f t := h.mono fun v hv => e ▸ (hv.2 : 0 ≤ f v)
    exact h0 (h2.hasDerivAt_eq_zero hf.self_of_nhds)
  neg_one h := by
    have h : (1 : ℝ) ≤ -1 := h
    norm_num at h
  pi_pos := Real.pi_pos
  lt_ne _ h := ne_of_gt h
  root_pos := (RootCalc.real E).pos
  root_mul c u h _ := Real.sqrt_mul (le_of_lt h) u
  not_int := three_half_ne_int
  three_half u h := by
    have h : 0 < u := h.resolve_right fun h => h.2.elim three_half_ne_int
    refine ⟨((RootCalc.real E).pos u h).1, ?_⟩
    change u ^ (3 * 2⁻¹ : ℝ) = u * √u
    rw [Real.sqrt_eq_rpow, show (3 * 2⁻¹ : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h,
      Real.rpow_one]
  three_half_pos _ h := .inl h
  arccosh_half u h := by
    have h : 1 ≤ u := h
    have h0 : 0 ≤ Real.arcosh u * 2⁻¹ := by have := Real.arcosh_nonneg h; positivity
    have h1 := Real.cosh_arcosh h
    have h2 := Real.cosh_two_mul (Real.arcosh u * 2⁻¹)
    have h3 := Real.cosh_sq (Real.arcosh u * 2⁻¹)
    rw [mul_comm 2 (_ * _), inv_mul_cancel_right₀ two_ne_zero, h1] at h2
    change √(-1 + u) = √2 * Real.sinh _ ∧ √(1 + u) = √2 * Real.cosh _
    rw [show -1 + u = 2 * Real.sinh (Real.arcosh u * 2⁻¹) ^ 2 by linarith,
      show 1 + u = 2 * Real.cosh (Real.arcosh u * 2⁻¹) ^ 2 by linarith,
      Real.sqrt_mul two_pos.le, Real.sqrt_mul two_pos.le,
      Real.sqrt_sq (Real.sinh_nonneg_iff.2 h0), Real.sqrt_sq (Real.cosh_pos _).le]
    exact ⟨rfl, rfl⟩
  arccos_half u h := by
    have h : -1 ≤ u ∧ u ≤ 1 := h
    have h0 := Real.arccos_nonneg u
    have h1 := Real.arccos_le_pi u
    have h4 := Real.cos_arccos h.1 h.2
    have h2 := Real.cos_two_mul (Real.arccos u * 2⁻¹)
    have h3 := Real.sin_sq_add_cos_sq (Real.arccos u * 2⁻¹)
    rw [mul_comm 2 (_ * _), inv_mul_cancel_right₀ two_ne_zero, h4] at h2
    refine ⟨⟨(intValue?_eq _ _).2 (by norm_num), by linarith [h.2]⟩,
      ⟨(intValue?_eq _ _).2 (by norm_num), by linarith [h.1]⟩, ?_⟩
    change √(1 - u) = √2 * Real.sin _ ∧ √(1 + u) = √2 * Real.cos _
    rw [show 1 - u = 2 * Real.sin (Real.arccos u * 2⁻¹) ^ 2 by linarith,
      show 1 + u = 2 * Real.cos (Real.arccos u * 2⁻¹) ^ 2 by linarith,
      Real.sqrt_mul two_pos.le, Real.sqrt_mul two_pos.le,
      Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)),
      Real.sqrt_sq (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))]
    exact ⟨rfl, rfl⟩

/-- A number with a positive real part is the principal root of its square. -/
theorem complex_sqrt_unique {z w : ℂ} (hz : 0 < z.re) (h : z ^ 2 = w) : FnC.sqrt w = z := by
  subst h
  rw [FnC.sqrt]
  exact Complex.sq_cpow_two_inv hz

theorem complex_sqrt_re {w : ℂ} (h : w ∈ Complex.slitPlane) : 0 < (FnC.sqrt w).re := by
  rw [FnC.sqrt, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h), Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.mem_slitPlane_iff_arg.1 h).1
  have h3 : (Complex.log w * (2⁻¹ : ℂ)).im = w.arg / 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]
    ring
  rw [h3]
  constructor <;> linarith

theorem complex_sq_mem {z : ℂ} (hz : 0 < z.re) : z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : z.im = 0
  · left; simp [pow_two, h]; positivity
  · right; simp only [pow_two, Complex.mul_im]
    intro h1
    exact mul_ne_zero hz.ne' h (by linarith)

theorem complex_sqrt_two_re : 0 < (FnC.sqrt 2).re :=
  complex_sqrt_re (by simp)

theorem complex_sqrt_two : FnC.sqrt 2 = (√2 : ℝ) := by
  refine complex_sqrt_unique (by simp) ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]; rfl

theorem complex_arccosh_half {u : ℂ} (h : u - 1 ∈ Complex.slitPlane) :
    FnC.sqrt (-1 + u) = FnC.sqrt 2 * Complex.sinh (FnC.arccosh u * 2⁻¹) ∧
      FnC.sqrt (1 + u) = FnC.sqrt 2 * Complex.cosh (FnC.arccosh u * 2⁻¹) := by
  have hα := complex_sqrt_re h
  have hβ := complex_sqrt_re (ComplexArccosh.add_one_mem h)
  have e1 := SymDeriv.FnC.sqrt_sq (u - 1)
  have e2 := SymDeriv.FnC.sqrt_sq (u + 1)
  have e3 := SymDeriv.FnC.sqrt_sq 2
  have e4 := complex_sqrt_two
  have e5 : (0 : ℝ) < √2 := by positivity
  have h1 := (ComplexArccosh.exp_arccosh u).1
  have h0 : Complex.log (Complex.exp (FnC.arccosh u)) = FnC.arccosh u := by rw [h1]; rfl
  rw [sub_eq_neg_add] at hα e1 h1
  rw [add_comm u 1] at hβ e2 h1
  generalize FnC.sqrt (-1 + u) = α at *
  generalize FnC.sqrt (1 + u) = β at *
  have hs : FnC.sqrt 2 ≠ 0 := fun h => by rw [h] at e3; norm_num at e3
  have hw : 0 < ((α + β) * (FnC.sqrt 2)⁻¹).re := by
    rw [e4, ← Complex.ofReal_inv, Complex.re_mul_ofReal, Complex.add_re]; positivity
  have h2 : Complex.exp (FnC.arccosh u * 2⁻¹) = (α + β) * (FnC.sqrt 2)⁻¹ := by
    have h3 : ((α + β) * (FnC.sqrt 2)⁻¹) ^ 2 = Complex.exp (FnC.arccosh u) := by
      rw [h1]; field_simp; linear_combination e1 + e2 - (u + α * β) * e3
    rw [← complex_sqrt_unique hw h3, FnC.sqrt, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      h0]
  have h3 : Complex.exp (-(FnC.arccosh u * 2⁻¹)) = (β - α) * (FnC.sqrt 2)⁻¹ := by
    rw [Complex.exp_neg, h2]
    refine inv_eq_of_mul_eq_one_right ?_
    field_simp
    linear_combination e2 - e1 - e3
  rw [Complex.sinh, Complex.cosh, h2, h3]
  constructor <;> field_simp <;> ring

theorem complex_arcsin_re {u : ℂ} (h : 1 - u ^ 2 ∈ Complex.slitPlane) :
    (FnC.arcsin u).re ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hs := complex_sqrt_re h
  have e := SymDeriv.FnC.sqrt_sq (1 - u ^ 2)
  rw [FnC.arcsin]
  generalize FnC.sqrt (1 - u ^ 2) = s at *
  have h1 : (Complex.I * u + s) * (-(Complex.I * u) + s) = 1 := by
    linear_combination e - u ^ 2 * Complex.I_sq
  have h2 : 0 < (Complex.I * u + s).re := by
    have h3 := eq_inv_of_mul_eq_one_right h1
    have h4 := congrArg Complex.re h3
    rw [Complex.inv_re] at h4
    by_contra hn
    rw [not_lt] at hn
    have h5 := div_nonpos_of_nonpos_of_nonneg hn (Complex.normSq_nonneg (Complex.I * u + s))
    rw [← h4] at h5
    simp only [Complex.add_re, Complex.neg_re] at hn h5
    linarith
  have h3 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl h2)
  have h4 : (-Complex.I * Complex.log (Complex.I * u + s)).re = (Complex.I * u + s).arg := by
    simp [Complex.log_im]
  rw [h4]
  exact abs_lt.1 h3

theorem complex_cos_re {z : ℂ} (h : z.re ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < (Complex.cos z).re := by
  rw [Complex.cos_eq]
  have := Real.cos_pos_of_mem_Ioo h
  have := Real.cosh_pos z.im
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_mul]
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, mul_zero, sub_zero]
  positivity

theorem complex_arccos_half {u : ℂ} (h : 1 - u ^ 2 ∈ Complex.slitPlane) :
    (1 - u ∈ Complex.slitPlane ∧ 1 + u ∈ Complex.slitPlane) ∧
    FnC.sqrt (1 - u) = FnC.sqrt 2 * Complex.sin (FnC.arccos u * 2⁻¹) ∧
      FnC.sqrt (1 + u) = FnC.sqrt 2 * Complex.cos (FnC.arccos u * 2⁻¹) := by
  have hr := complex_arcsin_re h
  have hc : Complex.cos (FnC.arccos u) = u := InvValues.complex.cos_arccos u h
  have e3 := SymDeriv.FnC.sqrt_sq 2
  have e4 := complex_sqrt_two
  have e5 : (0 : ℝ) < √2 := by positivity
  have hθ : (FnC.arccos u * 2⁻¹).re = Real.pi / 4 - (FnC.arcsin u).re / 2 := by
    rw [FnC.arccos, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal,
      Complex.sub_re, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    ring
  have h1 : 0 < (Complex.cos (FnC.arccos u * 2⁻¹)).re :=
    complex_cos_re (by rw [hθ]; constructor <;> linarith [hr.1, hr.2])
  have h2 : 0 < (Complex.sin (FnC.arccos u * 2⁻¹)).re := by
    rw [← Complex.cos_pi_div_two_sub]
    refine complex_cos_re ?_
    rw [Complex.sub_re, hθ, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    constructor <;> linarith [hr.1, hr.2]
  have h3 := Complex.cos_two_mul (FnC.arccos u * 2⁻¹)
  have h4 := Complex.sin_sq_add_cos_sq (FnC.arccos u * 2⁻¹)
  rw [mul_comm 2 (_ * _), inv_mul_cancel_right₀ two_ne_zero, hc] at h3
  have k1 : 0 < (FnC.sqrt 2 * Complex.sin (FnC.arccos u * 2⁻¹)).re := by
    rw [e4, Complex.re_ofReal_mul]; positivity
  have k2 : 0 < (FnC.sqrt 2 * Complex.cos (FnC.arccos u * 2⁻¹)).re := by
    rw [e4, Complex.re_ofReal_mul]; positivity
  have j1 : (FnC.sqrt 2 * Complex.sin (FnC.arccos u * 2⁻¹)) ^ 2 = 1 - u := by
    rw [mul_pow, e3]; linear_combination 2 * h4 + h3
  have j2 : (FnC.sqrt 2 * Complex.cos (FnC.arccos u * 2⁻¹)) ^ 2 = 1 + u := by
    rw [mul_pow, e3]; linear_combination -h3
  exact ⟨⟨j1 ▸ complex_sq_mem k1, j2 ▸ complex_sq_mem k2⟩, complex_sqrt_unique k1 j1,
    complex_sqrt_unique k2 j2⟩

theorem HalfCalc.complex (E : Ext ℂ) :
    HalfCalc (Interp.complex.withExt E) (PowerExt.complexWith E) where
  fn := FunCalc.complexWith E
  pos := PosCalc.complex E
  sign := SignCalc.complex E
  inv := ⟨InvCalc.complex.root_sq, InvCalc.complex.root, InvCalc.complex.root_nhds,
    InvCalc.complex.arctanh_ne, InvCalc.complex.arctanh, InvCalc.complex.arctanh_nhds,
    InvCalc.complex.arcsinh_root, InvCalc.complex.arcsinh, InvCalc.complex.arcsinh_nhds,
    InvCalc.complex.arccos_iff, InvCalc.complex.arcsin_root, InvCalc.complex.arcsin,
    InvCalc.complex.arccos, InvCalc.complex.arcsin_nhds, InvCalc.complex.arcsin_ne⟩
  val := ⟨InvValues.complex.sin_arcsin, InvValues.complex.cos_arcsin, InvValues.complex.cos_arccos,
    InvValues.complex.sin_arccos, InvValues.complex.sinh_arcsinh, InvValues.complex.cosh_arcsinh,
    InvValues.complex.arctanh_ln⟩
  ch := ⟨CoshCalc.complex.zero, CoshCalc.complex.root, CoshCalc.complex.arccosh,
    CoshCalc.complex.nhds, CoshCalc.complex.ne⟩
  chv := ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩
  radicand_ne f f' t hf h h0 := by
    obtain ⟨s, hs, ho, ht⟩ := eventually_nhds_iff.1 hf
    have h1 : DifferentiableOn ℂ f s := fun v hv =>
      (hs v hv).differentiableAt.differentiableWithinAt
    have h2 := (h1.analyticAt (ho.mem_nhds ht)).hasStrictDerivAt
    rw [hf.self_of_nhds.deriv] at h2
    exact Complex.slitPlane_ne_zero (slitPlane_of_eventually_defined h2 (h.mono fun _ h => h.2)
      fun _ => h0)
  neg_one h := by
    have h : (-1 : ℂ) - 1 ∈ Complex.slitPlane := h
    rw [Complex.mem_slitPlane_iff] at h
    norm_num at h
  pi_pos := ⟨rfl, Complex.ofReal_im _, by
    change (0 : ℂ).re < (Real.pi : ℂ).re; simpa using Real.pi_pos⟩
  lt_ne c h e := by
    have h : (0 : ℂ).re < c.re := h.2.2
    simp [e] at h
  root_pos := (RootCalc.complex E).pos
  root_mul c u hc hu := by
    obtain ⟨-, h1, h2⟩ := hc
    obtain ⟨-, h3, h4⟩ := hu
    have h2 : 0 < c.re := h2
    have h4 : 0 < u.re := h4
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, c = r := ⟨c.re, Complex.ext rfl (by simpa using h1)⟩
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = s := ⟨u.re, Complex.ext rfl (by simpa using h3)⟩
    exact Complex.mul_cpow_ofReal_nonneg h2.le h4.le _
  not_int := three_half_ne_int
  three_half u h := by
    have h : u ∈ Complex.slitPlane := h.resolve_right fun h => h.2.elim three_half_ne_int
    refine ⟨⟨(intValue?_eq _ _).2 (by norm_num), .inl h⟩, ?_⟩
    change u ^ (3 * 2⁻¹ : ℂ) = u * u ^ (2⁻¹ : ℂ)
    rw [show (3 * 2⁻¹ : ℂ) = 1 + 2⁻¹ by norm_num,
      Complex.cpow_add _ _ (Complex.slitPlane_ne_zero h), Complex.cpow_one]
  three_half_pos c h := .inl (Complex.mem_slitPlane_iff.2 (.inl h.2.2))
  arccosh_half _ h := complex_arccosh_half h
  arccos_half _ h := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := complex_arccos_half h
    exact ⟨⟨(intValue?_eq _ _).2 (by norm_num), .inl h1⟩,
      ⟨(intValue?_eq _ _).2 (by norm_num), .inl h2⟩, h3⟩

/-! ### The common part -/

/-- `p` and `q` are half-angle functions of `θ` near `t`, with `p² = e d x²`, `θ' = f d x / (p q)`,
and `q' = σ p θ'`. -/
structure HalfArc (I : Interp 𝕜) (e f σ d t : 𝕜) (θ p q : 𝕜 → 𝕜) : Prop where
  t_ne : t ≠ 0
  d_ne : d ≠ 0
  e_ne : e ≠ 0
  p_ne : p t ≠ 0
  q_ne : q t ≠ 0
  near : ∀ᶠ v in 𝓝 t, p v ^ 2 = e * d * v ^ 2
  dθ : ∀ᶠ v in 𝓝 t, HasDerivAt θ (f * d * v * (p v * q v)⁻¹) v
  dp : HasDerivAt p (p t * t⁻¹) t
  dq : HasDerivAt q (σ * p t * (f * d * t * (p t * q t)⁻¹)) t

namespace HalfArc

variable {e f σ d t a b g h R' : 𝕜} {θ p q R G : 𝕜 → 𝕜}

theorem sq (H : HalfArc I e f σ d t θ p q) : p t ^ 2 = e * d * t ^ 2 := H.near.self_of_nhds

theorem v_ne (H : HalfArc I e f σ d t θ p q) : ∀ᶠ v in 𝓝 t, v ≠ 0 :=
  eventually_ne_nhds H.t_ne

theorem p_near (H : HalfArc I e f σ d t θ p q) : ∀ᶠ v in 𝓝 t, p v ≠ 0 :=
  H.dp.continuousAt.eventually_ne H.p_ne

/-- `x/p` is a multiple of `p/x`. -/
theorem flip (H : HalfArc I e f σ d t θ p q) :
    ∀ᶠ v in 𝓝 t, v * (p v)⁻¹ = (e * d)⁻¹ * (p v * v⁻¹) := by
  filter_upwards [H.near, H.v_ne, H.p_near] with v h1 h2 h3
  have h4 := H.d_ne
  have h5 := H.e_ne
  field_simp
  linear_combination -h1

theorem ratio (H : HalfArc I e f σ d t θ p q) : HasDerivAt (fun v => p v * v⁻¹) 0 t :=
  (H.dp.fun_mul (hasDerivAt_inv H.t_ne)).congr_deriv (by have := H.t_ne; field_simp; ring)

/-- `u = a + b θ`. -/
theorem du (H : HalfArc I e f σ d t θ p q) :
    HasDerivAt (fun v => a + b * θ v) (b * (f * d * t * (p t * q t)⁻¹)) t :=
  (H.dθ.self_of_nhds.const_mul b).const_add a

theorem u_ne (C : HalfCalc I P) (H : HalfArc I e f σ d t θ p q) (hb : b ≠ 0) (hf : f ≠ 0)
    (hu : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * θ v) 2) : a + b * θ t ≠ 0 :=
  C.radicand_ne (fun v => a + b * θ v) (fun v => b * (f * d * v * (p v * q v)⁻¹)) t
    (H.dθ.mono fun _ h => (h.const_mul b).const_add a) hu
    (mul_ne_zero hb (mul_ne_zero (mul_ne_zero (mul_ne_zero hf H.d_ne) H.t_ne)
      (inv_ne_zero (mul_ne_zero H.p_ne H.q_ne))))

theorem dR (C : HalfCalc I P) (H : HalfArc I e f σ d t θ p q)
    (hu : I.rootDefined (a + b * θ t) 2) (h0 : a + b * θ t ≠ 0) :
    HasDerivAt (fun v => I.root (a + b * θ v) 2)
      (2⁻¹ * (I.root (a + b * θ t) 2)⁻¹ * (b * (f * d * t * (p t * q t)⁻¹))) t :=
  HasDerivAt.comp t (h₂ := fun w => I.root w 2) (h := fun v => a + b * θ v)
    (C.inv.root _ hu h0) H.du

theorem two_ne (C : HalfCalc I P) : (2 : 𝕜) ≠ 0 := fun h => by simpa [h] using C.fn.half

/-- `∫ √u`. -/
theorem int_root (H : HalfArc I e f σ d t θ p q) (hR : HasDerivAt R R' t)
    (hG : HasDerivAt G (g * (R' * p t)) t) (hg : g * (e * d) = -1) :
    HasDerivAt (fun v => v * R v + p v * v⁻¹ * G v) (R t) t := by
  refine (((hasDerivAt_id' t).fun_mul hR).fun_add (H.ratio.fun_mul hG)).congr_deriv ?_
  have h1 := H.t_ne
  have h2 := H.sq
  field_simp
  linear_combination R' * g * h2 + R' * t ^ 2 * hg

/-- `∫ 1/√u`. -/
theorem int_inv_root (C : HalfCalc I P) (H : HalfArc I e f σ d t θ p q) {r : 𝕜} (hr : r ≠ 0)
    (hG : HasDerivAt G (g * (2⁻¹ * r⁻¹ * (b * (f * d * t * (p t * q t)⁻¹)) * q t)) t)
    (hg : g * (b * f * d) = 2) : HasDerivAt (fun v => p v * v⁻¹ * G v) r⁻¹ t := by
  refine (H.ratio.fun_mul hG).congr_deriv ?_
  have h1 := H.t_ne
  have h2 := H.p_ne
  have h3 := H.q_ne
  have h4 := two_ne C
  field_simp
  linear_combination hg

/-- `∫ u^(-3/2)`. -/
theorem int_three_half (C : HalfCalc I P) (H : HalfArc I e f σ d t θ p q) (hb : b ≠ 0)
    (hu : I.rootDefined (a + b * θ t) 2) (h0 : a + b * θ t ≠ 0)
    (hG : HasDerivAt G (g * (2⁻¹ * (I.root (a + b * θ t) 2)⁻¹ *
      (b * (f * d * t * (p t * q t)⁻¹)) * p t)) t)
    (hg : g * b = -(2 * h * σ)) (hh : h * (b * f * d) = -2) :
    HasDerivAt (fun v => p v * v⁻¹ * (h * (q v * (I.root (a + b * θ v) 2)⁻¹) + G v))
      ((a + b * θ t) * I.root (a + b * θ t) 2)⁻¹ t := by
  have hr := C.inv.root_ne hu h0
  have h5 := C.inv.root_sq _ hu
  refine (H.ratio.fun_mul ((((H.dq.fun_mul ((H.dR C hu h0).fun_inv hr)).const_mul h)).fun_add
    hG)).congr_deriv ?_
  have h1 := H.t_ne
  have h2 := H.p_ne
  have h3 := H.q_ne
  have h4 := two_ne C
  generalize I.root (a + b * θ t) 2 = r at *
  rw [← h5] at h0 ⊢
  obtain rfl : g = -(2 * h * σ) * b⁻¹ := by rw [← hg]; field_simp
  field_simp
  linear_combination -q t * hh

/-- `∫ 1/u`. -/
theorem int_inv (H : HalfArc I e f σ d t θ p q) {u : 𝕜} (hu : u ≠ 0)
    (hG : HasDerivAt G (g * (b * (f * d * t * (p t * q t)⁻¹) * u⁻¹ * q t)) t)
    (hg : g * (b * f * d) = 1) : HasDerivAt (fun v => p v * v⁻¹ * G v) u⁻¹ t := by
  refine (H.ratio.fun_mul hG).congr_deriv ?_
  have h1 := H.t_ne
  have h2 := H.p_ne
  have h3 := H.q_ne
  field_simp
  linear_combination hg

/-- `∫ 1/u²`. -/
theorem int_inv_sq (H : HalfArc I e f σ d t θ p q) (h0 : a + b * θ t ≠ 0)
    (hG : HasDerivAt G (g * (b * (f * d * t * (p t * q t)⁻¹) * (a + b * θ t)⁻¹ * p t)) t)
    (hg : g * b = -(h * σ)) (hh : h * (b * f * d) = -1) :
    HasDerivAt (fun v => p v * v⁻¹ * (h * (q v * (a + b * θ v)⁻¹) + G v))
      ((a + b * θ t) ^ 2)⁻¹ t := by
  refine (H.ratio.fun_mul ((((H.dq.fun_mul (H.du.fun_inv h0)).const_mul h)).fun_add
    hG)).congr_deriv ?_
  have h1 := H.t_ne
  have h2 := H.p_ne
  have h3 := H.q_ne
  generalize a + b * θ t = u at *
  field_simp
  linear_combination (f * d * u * p t) * hg - q t * hh

end HalfArc

/-! ### The five functions -/

section arcs

variable {c d t : 𝕜}

theorem half_square_deriv (c d t : 𝕜) : HasDerivAt (fun v => c + d * v ^ 2) (2 * d * t) t :=
  (((hasDerivAt_pow 2 t).const_mul d).const_add c).congr_deriv (by push_cast; ring)

theorem half_comp {F F' : 𝕜 → 𝕜} {θ : 𝕜 → 𝕜} {θ' : 𝕜} (hF : ∀ u, HasDerivAt F (F' u) u)
    (h : HasDerivAt θ θ' t) :
    HasDerivAt (fun v => F (θ v * 2⁻¹)) (F' (θ t * 2⁻¹) * (θ' * 2⁻¹)) t :=
  (hF _).comp t (h.mul_const _)

/-- Doubling the half angle. -/
theorem HalfCalc.double (C : HalfCalc I P) (u : 𝕜) :
    (I.fn .cosh u = 1 + 2 * I.fn .sinh (u * 2⁻¹) ^ 2 ∧
      I.fn .sinh u = 2 * (I.fn .sinh (u * 2⁻¹) * I.fn .cosh (u * 2⁻¹))) ∧
    I.cos u = 1 - 2 * I.sin (u * 2⁻¹) ^ 2 ∧
      I.sin u = 2 * (I.sin (u * 2⁻¹) * I.cos (u * 2⁻¹)) := by
  have h2 := HalfArc.two_ne C
  have h3 : u = 2 * (u * 2⁻¹) := by field_simp
  have h4 : u = u * 2⁻¹ + u * 2⁻¹ := by field_simp; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have e := C.fn.exp_ne (u * 2⁻¹)
    rw [C.fn.cosh_exp, C.fn.sinh_exp]
    nth_rw 1 2 [h4]
    rw [C.fn.exp_add]
    generalize I.exp (u * 2⁻¹) = w at *
    field_simp
    ring
  · have e := C.fn.exp_ne (u * 2⁻¹)
    rw [C.fn.sinh_exp, C.fn.cosh_exp, C.fn.sinh_exp]
    nth_rw 1 2 [h4]
    rw [C.fn.exp_add]
    generalize I.exp (u * 2⁻¹) = w at *
    field_simp
    ring
  · nth_rw 1 [h3]; exact C.fn.cos_two _
  · nth_rw 1 [h3]; rw [C.fn.sin_two]; ring

/-- `θ = arccosh (c + d x²)`: the derivative, `sinh θ`, and `cosh θ`. -/
theorem HalfCalc.arccosh_near (C : HalfCalc I P) (ht : t ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (c + d * v ^ 2)) : ∀ᶠ v in 𝓝 t,
      I.fn .sinh (I.fn .arccosh (c + d * v ^ 2) * 2⁻¹) *
        I.fn .cosh (I.fn .arccosh (c + d * v ^ 2) * 2⁻¹) ≠ 0 ∧
      HasDerivAt (fun v => I.fn .arccosh (c + d * v ^ 2)) (1 * d * v *
        (I.fn .sinh (I.fn .arccosh (c + d * v ^ 2) * 2⁻¹) *
          I.fn .cosh (I.fn .arccosh (c + d * v ^ 2) * 2⁻¹))⁻¹) v := by
  have h2 := HalfArc.two_ne C
  filter_upwards [h.eventually_nhds, eventually_ne_nhds ht] with v hv hv0
  have hs := half_square_deriv c d v
  have h3 := C.ch.ne _ _ v hv hs (by simp [h2, hd, hv0])
  have h4 := hv.self_of_nhds
  obtain ⟨r1, r2, r3⟩ := C.ch.root _ h4
  have h5 := (C.ch.arccosh _ h4 h3).comp v hs
  rw [← mul_inv, ← C.chv.sinh_arccosh _ h4, (C.double _).1.2] at h5
  have h6 : I.fn .sinh (I.fn .arccosh (c + d * v ^ 2)) ≠ 0 := by
    rw [C.chv.sinh_arccosh _ h4]
    exact mul_ne_zero (C.inv.root_ne r1 h3) (C.inv.root_ne r2 r3)
  rw [(C.double _).1.2] at h6
  have h7 := right_ne_zero_of_mul h6
  refine ⟨h7, h5.congr_deriv ?_⟩
  field_simp

/-- `θ = arccosh (1 + d x²)`. -/
theorem HalfCalc.arccosh_one (C : HalfCalc I P) (ht : t ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (1 + d * v ^ 2)) :
    HalfArc I 2⁻¹ 1 2⁻¹ d t (fun v => I.fn .arccosh (1 + d * v ^ 2))
      (fun v => I.fn .sinh (I.fn .arccosh (1 + d * v ^ 2) * 2⁻¹))
      (fun v => I.fn .cosh (I.fn .arccosh (1 + d * v ^ 2) * 2⁻¹)) := by
  have h2 := HalfArc.two_ne C
  have h1 := C.arccosh_near ht hd h
  obtain ⟨n0, d0⟩ := h1.self_of_nhds
  have n1 := left_ne_zero_of_mul n0
  have n2 := right_ne_zero_of_mul n0
  have hn : ∀ᶠ v in 𝓝 t,
      I.fn .sinh (I.fn .arccosh (1 + d * v ^ 2) * 2⁻¹) ^ 2 = 2⁻¹ * d * v ^ 2 :=
    h.mono fun v hv => by
      have := C.chv.cosh_arccosh _ hv
      rw [(C.double _).1.1] at this
      linear_combination 2⁻¹ * this - (I.fn .sinh (I.fn .arccosh (1 + d * v ^ 2) * 2⁻¹) ^ 2) *
        C.fn.half
  refine ⟨ht, hd, inv_ne_zero h2, n1, n2, hn, h1.mono fun _ h => h.2,
    (half_comp C.fn.sinh d0).congr_deriv ?_, (half_comp C.fn.cosh d0).congr_deriv (by ring)⟩
  have h3 := hn.self_of_nhds
  generalize I.fn .sinh (I.fn .arccosh (1 + d * t ^ 2) * 2⁻¹) = r at *
  generalize I.fn .cosh (I.fn .arccosh (1 + d * t ^ 2) * 2⁻¹) = w at *
  field_simp at h3 ⊢
  linear_combination -h3

/-- `θ = arccosh (-1 + d x²)`. -/
theorem HalfCalc.arccosh_neg_one (C : HalfCalc I P) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (-1 + d * v ^ 2)) :
    HalfArc I 2⁻¹ 1 2⁻¹ d t (fun v => I.fn .arccosh (-1 + d * v ^ 2))
      (fun v => I.fn .cosh (I.fn .arccosh (-1 + d * v ^ 2) * 2⁻¹))
      (fun v => I.fn .sinh (I.fn .arccosh (-1 + d * v ^ 2) * 2⁻¹)) := by
  have h2 := HalfArc.two_ne C
  have ht : t ≠ 0 := by
    rintro rfl
    exact C.neg_one (by simpa using h.self_of_nhds)
  have h1 := C.arccosh_near ht hd h
  obtain ⟨n0, d0⟩ := h1.self_of_nhds
  have n1 := left_ne_zero_of_mul n0
  have n2 := right_ne_zero_of_mul n0
  have hn : ∀ᶠ v in 𝓝 t,
      I.fn .cosh (I.fn .arccosh (-1 + d * v ^ 2) * 2⁻¹) ^ 2 = 2⁻¹ * d * v ^ 2 :=
    h.mono fun v hv => by
      have := C.chv.cosh_arccosh _ hv
      rw [(C.double _).1.1] at this
      rw [C.fn.hsq]
      linear_combination 2⁻¹ * this -
        (1 + (I.fn .sinh (I.fn .arccosh (-1 + d * v ^ 2) * 2⁻¹) ^ 2)) *
        C.fn.half
  refine ⟨ht, hd, inv_ne_zero h2, n2, n1, hn, h1.mono fun _ h => ?_,
    (half_comp C.fn.cosh d0).congr_deriv ?_, (half_comp C.fn.sinh d0).congr_deriv ?_⟩
  · rw [mul_comm (I.fn .cosh _)]; exact h.2
  · have h3 := hn.self_of_nhds
    generalize I.fn .sinh (I.fn .arccosh (-1 + d * t ^ 2) * 2⁻¹) = r at *
    generalize I.fn .cosh (I.fn .arccosh (-1 + d * t ^ 2) * 2⁻¹) = w at *
    field_simp at h3 ⊢
    linear_combination -h3
  · generalize I.fn .sinh (I.fn .arccosh (-1 + d * t ^ 2) * 2⁻¹) = r at *
    generalize I.fn .cosh (I.fn .arccosh (-1 + d * t ^ 2) * 2⁻¹) = w at *
    field_simp

/-- `θ = arccos (c + d x²)`: the derivative. -/
theorem HalfCalc.arccos_near (C : HalfCalc I P) (ht : t ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (c + d * v ^ 2)) : ∀ᶠ v in 𝓝 t,
      I.sin (I.fn .arccos (c + d * v ^ 2) * 2⁻¹) * I.cos (I.fn .arccos (c + d * v ^ 2) * 2⁻¹) ≠ 0 ∧
      HasDerivAt (fun v => I.fn .arccos (c + d * v ^ 2)) (-1 * d * v *
        (I.sin (I.fn .arccos (c + d * v ^ 2) * 2⁻¹) *
          I.cos (I.fn .arccos (c + d * v ^ 2) * 2⁻¹))⁻¹) v := by
  have h2 := HalfArc.two_ne C
  filter_upwards [h.eventually_nhds, eventually_ne_nhds ht] with v hv hv0
  have hs := half_square_deriv c d v
  have h4 := hv.self_of_nhds
  have h4' := (C.inv.arccos_iff _).1 h4
  have h3 := C.inv.arcsin_ne _ _ v (hv.mono fun _ h => (C.inv.arccos_iff _).1 h) hs
    (by simp [h2, hd, hv0])
  have h5 := (C.inv.arccos _ h4' h3).comp v hs
  rw [← C.val.sin_arccos _ h4, (C.double _).2.2] at h5
  have h6 : I.sin (I.fn .arccos (c + d * v ^ 2)) ≠ 0 := by
    rw [C.val.sin_arccos _ h4]
    exact C.inv.root_ne (C.inv.arcsin_root _ h4') h3
  rw [(C.double _).2.2] at h6
  have h7 := right_ne_zero_of_mul h6
  refine ⟨h7, h5.congr_deriv ?_⟩
  field_simp

/-- `θ = arccos (1 + d x²)`. -/
theorem HalfCalc.arccos_one (C : HalfCalc I P) (ht : t ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (1 + d * v ^ 2)) :
    HalfArc I (-2⁻¹) (-1) (-2⁻¹) d t (fun v => I.fn .arccos (1 + d * v ^ 2))
      (fun v => I.sin (I.fn .arccos (1 + d * v ^ 2) * 2⁻¹))
      (fun v => I.cos (I.fn .arccos (1 + d * v ^ 2) * 2⁻¹)) := by
  have h2 := HalfArc.two_ne C
  have h1 := C.arccos_near ht hd h
  obtain ⟨n0, d0⟩ := h1.self_of_nhds
  have n1 := left_ne_zero_of_mul n0
  have n2 := right_ne_zero_of_mul n0
  have hn : ∀ᶠ v in 𝓝 t,
      I.sin (I.fn .arccos (1 + d * v ^ 2) * 2⁻¹) ^ 2 = -2⁻¹ * d * v ^ 2 :=
    h.mono fun v hv => by
      have := C.val.cos_arccos _ hv
      rw [(C.double _).2.1] at this
      linear_combination -2⁻¹ * this - (I.sin (I.fn .arccos (1 + d * v ^ 2) * 2⁻¹) ^ 2) *
        C.fn.half
  refine ⟨ht, hd, neg_ne_zero.2 (inv_ne_zero h2), n1, n2, hn, h1.mono fun _ h => h.2,
    (half_comp C.fn.sin d0).congr_deriv ?_, (half_comp C.fn.cos d0).congr_deriv (by ring)⟩
  have h3 := hn.self_of_nhds
  generalize I.sin (I.fn .arccos (1 + d * t ^ 2) * 2⁻¹) = r at *
  generalize I.cos (I.fn .arccos (1 + d * t ^ 2) * 2⁻¹) = w at *
  field_simp at h3 ⊢
  linear_combination -h3

/-- `θ = arccos (-1 + d x²)`. -/
theorem HalfCalc.arccos_neg_one (C : HalfCalc I P) (ht : t ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (-1 + d * v ^ 2)) :
    HalfArc I 2⁻¹ (-1) 2⁻¹ d t (fun v => I.fn .arccos (-1 + d * v ^ 2))
      (fun v => I.cos (I.fn .arccos (-1 + d * v ^ 2) * 2⁻¹))
      (fun v => I.sin (I.fn .arccos (-1 + d * v ^ 2) * 2⁻¹)) := by
  have h2 := HalfArc.two_ne C
  have h1 := C.arccos_near ht hd h
  obtain ⟨n0, d0⟩ := h1.self_of_nhds
  have n1 := left_ne_zero_of_mul n0
  have n2 := right_ne_zero_of_mul n0
  have hn : ∀ᶠ v in 𝓝 t,
      I.cos (I.fn .arccos (-1 + d * v ^ 2) * 2⁻¹) ^ 2 = 2⁻¹ * d * v ^ 2 :=
    h.mono fun v hv => by
      have := C.val.cos_arccos _ hv
      have h3 := C.fn.sq (I.fn .arccos (-1 + d * v ^ 2) * 2⁻¹)
      rw [(C.double _).2.1] at this
      linear_combination 2⁻¹ * this + h3 - (1 - (I.sin (I.fn .arccos (-1 + d * v ^ 2) * 2⁻¹) ^ 2)) *
        C.fn.half
  refine ⟨ht, hd, inv_ne_zero h2, n2, n1, hn, h1.mono fun _ h => ?_,
    (half_comp C.fn.cos d0).congr_deriv ?_, (half_comp C.fn.sin d0).congr_deriv ?_⟩
  · rw [mul_comm (I.cos _)]; exact h.2
  · have h3 := hn.self_of_nhds
    generalize I.sin (I.fn .arccos (-1 + d * t ^ 2) * 2⁻¹) = r at *
    generalize I.cos (I.fn .arccos (-1 + d * t ^ 2) * 2⁻¹) = w at *
    field_simp at h3 ⊢
    linear_combination -h3
  · generalize I.sin (I.fn .arccos (-1 + d * t ^ 2) * 2⁻¹) = r at *
    generalize I.cos (I.fn .arccos (-1 + d * t ^ 2) * 2⁻¹) = w at *
    field_simp

/-- `θ = arcsin (c + d x²)` with `c² = 1`. -/
theorem HalfCalc.arcsin_unit (C : HalfCalc I P) (ht : t ≠ 0) (hd : d ≠ 0) (hc : c ^ 2 = 1)
    (h : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (c + d * v ^ 2)) :
    HalfArc I (-c) 2 (c * 2⁻¹) d t (fun v => I.fn .arcsin (c + d * v ^ 2))
      (fun v => I.cos (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹) +
        -(c * I.sin (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹)))
      (fun v => I.cos (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹) +
        c * I.sin (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹)) := by
  have h2 := HalfArc.two_ne C
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hpq : ∀ θ : 𝕜, (I.cos (θ * 2⁻¹) + -(c * I.sin (θ * 2⁻¹))) *
      (I.cos (θ * 2⁻¹) + c * I.sin (θ * 2⁻¹)) = I.cos θ := fun θ => by
    linear_combination -(C.double θ).2.1 + C.fn.sq (θ * 2⁻¹) - I.sin (θ * 2⁻¹) ^ 2 * hc
  have h1 : ∀ᶠ v in 𝓝 t, I.cos (I.fn .arcsin (c + d * v ^ 2)) ≠ 0 ∧
      HasDerivAt (fun v => I.fn .arcsin (c + d * v ^ 2))
        (2 * d * v * (I.cos (I.fn .arcsin (c + d * v ^ 2)))⁻¹) v := by
    filter_upwards [h.eventually_nhds, eventually_ne_nhds ht] with v hv hv0
    have hs := half_square_deriv c d v
    have h4 := hv.self_of_nhds
    have h3 := C.inv.arcsin_ne _ _ v hv hs (by simp [h2, hd, hv0])
    have h5 := (C.inv.arcsin _ h4 h3).comp v hs
    rw [C.val.cos_arcsin _ h4]
    exact ⟨C.inv.root_ne (C.inv.arcsin_root _ h4) h3, h5.congr_deriv (by ring)⟩
  obtain ⟨n0, d0⟩ := h1.self_of_nhds
  have hn : ∀ᶠ v in 𝓝 t, (I.cos (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹) +
      -(c * I.sin (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹))) ^ 2 = -c * d * v ^ 2 :=
    h.mono fun v hv => by
      have h3 := C.val.sin_arcsin _ hv
      rw [(C.double _).2.2] at h3
      linear_combination C.fn.sq (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹) - c * h3 +
        (I.sin (I.fn .arcsin (c + d * v ^ 2) * 2⁻¹) ^ 2 - 1) * hc
  have h3 := hn.self_of_nhds
  have h4 := hpq (I.fn .arcsin (c + d * t ^ 2))
  have h5 := n0
  rw [← h4] at h5
  have n1 := left_ne_zero_of_mul h5
  have n2 := right_ne_zero_of_mul h5
  have dc := half_comp C.fn.cos d0
  have ds := half_comp C.fn.sin d0
  refine ⟨ht, hd, neg_ne_zero.2 hc0, n1, n2, hn, h1.mono fun v h => by rw [hpq]; exact h.2,
    (dc.fun_add (ds.const_mul c).fun_neg).congr_deriv ?_,
    (dc.fun_add (ds.const_mul c)).congr_deriv ?_⟩
  all_goals
    rw [← h4]
    generalize I.sin (I.fn .arcsin (c + d * t ^ 2) * 2⁻¹) = s at *
    generalize I.cos (I.fn .arcsin (c + d * t ^ 2) * 2⁻¹) = k at *
  · have h6 : (k + -(c * s)) * t⁻¹ = -(c * d * t) * (k + -(c * s))⁻¹ := by
      field_simp; linear_combination h3
    rw [h6]
    have h7 : -s * (2 * d * t * ((k + -(c * s)) * (k + c * s))⁻¹ * 2⁻¹) +
        -(c * (k * (2 * d * t * ((k + -(c * s)) * (k + c * s))⁻¹ * 2⁻¹))) =
        -((c * k + s) * (k + c * s)⁻¹) * (d * t * (k + -(c * s))⁻¹) := by
      rw [mul_inv]; field_simp; ring
    have h8 : (c * k + s) * (k + c * s)⁻¹ = c := by
      rw [← div_eq_mul_inv, div_eq_iff n2]; linear_combination -s * hc
    rw [h7, h8]; ring
  · rw [mul_inv]
    have h8 : -s + c * k = c * (k + -(c * s)) := by linear_combination s * hc
    linear_combination (d * t * ((k + -(c * s))⁻¹ * (k + c * s)⁻¹) * (2 * 2⁻¹)) * h8

end arcs

/-! ### The special functions -/

section special

variable {a b c k m t x R' u' : 𝕜} {R u G GE GEi GS GC : 𝕜 → 𝕜} {D : Set 𝕜} {f : 𝕜 → 𝕜}
  {s : OMSymbol}

theorem HalfCalc.two_pos (C : HalfCalc I P) : I.lt 0 2 := by
  have := (C.sign.lt_int 0 2).2 (by norm_num)
  simpa using this

/-- `√(π/2) · 2/√π · 1/√(2 b) = 1/√b`. -/
theorem HalfCalc.erf_factor (C : HalfCalc I P) (hb : I.lt 0 b) :
    I.root (I.pi * 2⁻¹) 2 * (2 * (I.root I.pi 2)⁻¹ * (I.root (2 * b) 2)⁻¹) = (I.root b 2)⁻¹ := by
  have h2 := C.two_pos
  have h2' := HalfArc.two_ne C
  have h1 : I.lt 0 1 := by have := (C.sign.lt_int 0 1).2 (by norm_num); simpa using this
  have r2 := (C.root_pos _ h2).2
  have r1 : I.root 1 2 = 1 := by
    have := C.root_mul 2 1 h2 h1
    rw [mul_one] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right r2
  have r3 : I.root 2⁻¹ 2 = (I.root 2 2)⁻¹ := by
    have := C.root_mul 2 2⁻¹ h2 (C.pos.inv _ h2)
    rw [mul_inv_cancel₀ h2', r1] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  rw [C.root_mul _ _ C.pi_pos (C.pos.inv _ h2), C.root_mul _ _ h2 hb, r3]
  have r4 := C.sign.rootPi_ne
  have r5 := (C.root_pos _ hb).2
  have r6 := C.inv.root_sq _ (C.root_pos _ h2).1
  field_simp
  linear_combination -r6

theorem half_arg (hb : b ≠ 0) :
    (a + b * x) * (b⁻¹ * 2⁻¹) = a * (b⁻¹ * 2⁻¹) + x * 2⁻¹ := by
  field_simp

/-- The `Erfi` and `Erf` terms, for `R = √(a + b x)`. -/
theorem HalfCalc.erf_pair (C : HalfCalc I P) (hE : IsErf I GE) (hEi : IsErfi I GEi)
    (hb : I.lt 0 b) (hR : HasDerivAt R R' t) (hs : R t ^ 2 = a + b * x) :
    HasDerivAt (fun v => I.root (I.pi * 2⁻¹) 2 *
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
          GEi (R v * (I.root (2 * b) 2)⁻¹))
      ((I.root b 2)⁻¹ * R' * (I.fn .cosh (x * 2⁻¹) + I.fn .sinh (x * 2⁻¹))) t ∧
    HasDerivAt (fun v => I.root (I.pi * 2⁻¹) 2 *
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
          GE (R v * (I.root (2 * b) 2)⁻¹))
      ((I.root b 2)⁻¹ * R' * (I.fn .cosh (x * 2⁻¹) - I.fn .sinh (x * 2⁻¹))) t := by
  have h2 := HalfArc.two_ne C
  have hb0 := C.lt_ne _ hb
  have hz : (R t * (I.root (2 * b) 2)⁻¹) ^ 2 = a * (b⁻¹ * 2⁻¹) + x * 2⁻¹ := by
    rw [mul_pow, inv_pow, hs, C.inv.root_sq _ (C.root_pos _ (C.pos.mul _ _ C.two_pos hb)).1,
      mul_inv, mul_comm 2⁻¹, half_arg hb0]
  have d1 := (hEi.comp (hR.mul_const (I.root (2 * b) 2)⁻¹)).const_mul (I.root (I.pi * 2⁻¹) 2 *
    (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -I.fn .sinh (a * (b⁻¹ * 2⁻¹))))
  have d2 := (hE.comp (hR.mul_const (I.root (2 * b) 2)⁻¹)).const_mul (I.root (I.pi * 2⁻¹) 2 *
    (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + I.fn .sinh (a * (b⁻¹ * 2⁻¹))))
  rw [hz, C.fn.exp_add] at d1 d2
  have e1 := C.fn.exp_ne (a * (b⁻¹ * 2⁻¹))
  have e2 := C.fn.exp_ne (x * 2⁻¹)
  have hk := C.erf_factor hb
  simp only [C.fn.cosh_exp, C.fn.sinh_exp] at d1 d2 ⊢
  generalize I.exp (a * (b⁻¹ * 2⁻¹)) = A at *
  generalize I.exp (x * 2⁻¹) = X at *
  constructor
  · refine d1.congr_deriv ?_
    rw [← hk]; field_simp; ring
  · refine d2.congr_deriv ?_
    rw [← hk]; field_simp; ring

/-- `cos (c z)` and `sin (c z)` for `c = ±1`. -/
theorem HalfCalc.unit_mul (C : HalfCalc I P) (hc : c ^ 2 = 1) (z : 𝕜) :
    I.cos (c * z) = I.cos z ∧ I.sin (c * z) = c * I.sin z := by
  rcases mul_self_eq_one_iff.1 ((pow_two c).symm.trans hc) with rfl | rfl
  · simp
  · simp [C.sign.cos_neg, C.sign.sin_neg]

/-- The `FresnelC` and `FresnelS` terms, for `R = √(a + b x)`. -/
theorem HalfCalc.fresnel_pair (C : HalfCalc I P) (hS : IsFresnelS I GS) (hC : IsFresnelC I GC)
    (hb : b ≠ 0) (hc : c ^ 2 = 1) (hm : I.pi * m ^ 2 = c * b⁻¹) (hR : HasDerivAt R R' t)
    (hs : R t ^ 2 = a + b * x) :
    HasDerivAt (fun v => GC (m * R v)) (m * R' *
      (I.cos (a * (b⁻¹ * 2⁻¹)) * I.cos (x * 2⁻¹) - I.sin (a * (b⁻¹ * 2⁻¹)) * I.sin (x * 2⁻¹))) t ∧
    HasDerivAt (fun v => GS (m * R v)) (m * R' * (c *
      (I.sin (a * (b⁻¹ * 2⁻¹)) * I.cos (x * 2⁻¹) +
        I.cos (a * (b⁻¹ * 2⁻¹)) * I.sin (x * 2⁻¹)))) t := by
  have hz : I.pi * 2⁻¹ * (m * R t) ^ 2 = c * (a * (b⁻¹ * 2⁻¹) + x * 2⁻¹) := by
    rw [mul_pow, hs, ← half_arg hb]
    linear_combination 2⁻¹ * (a + b * x) * hm
  have d1 := hC.comp (hR.const_mul m)
  have d2 := hS.comp (hR.const_mul m)
  rw [hz] at d1 d2
  rw [(C.unit_mul hc _).1, C.fn.cos_add] at d1
  rw [(C.unit_mul hc _).2, C.fn.sin_add] at d2
  exact ⟨d1.congr_deriv (by ring), d2.congr_deriv (by ring)⟩

/-- A function `G` with `G'(z) = f(z)/z` at a multiple of `u`. -/
theorem _root_.OSR.Toolkit.IntegralCalc.multiple (ic : IntegralCalc I s G f D)
    (hu : HasDerivAt u u' t) (hz : u t * k ∈ D) (h0 : u t ≠ 0) (hk : k ≠ 0) :
    HasDerivAt (fun v => G (u v * k)) (u' * (u t)⁻¹ * f (u t * k)) t := by
  obtain ⟨G', h1, h2⟩ := ic.deriv _ hz
  refine (h1.comp t (hu.mul_const k)).congr_deriv ?_
  rw [← h2]
  field_simp

theorem HalfCalc.cosh_add (C : HalfCalc I P) (u v : 𝕜) : I.fn .cosh (u + v) =
    I.fn .cosh u * I.fn .cosh v + I.fn .sinh u * I.fn .sinh v := by
  have h2 := HalfArc.two_ne C
  have e1 := C.fn.exp_ne u
  have e2 := C.fn.exp_ne v
  simp only [C.fn.cosh_exp, C.fn.sinh_exp, C.fn.exp_add]
  field_simp
  ring

theorem HalfCalc.sinh_add (C : HalfCalc I P) (u v : 𝕜) : I.fn .sinh (u + v) =
    I.fn .sinh u * I.fn .cosh v + I.fn .cosh u * I.fn .sinh v := by
  have h2 := HalfArc.two_ne C
  have e1 := C.fn.exp_ne u
  have e2 := C.fn.exp_ne v
  simp only [C.fn.cosh_exp, C.fn.sinh_exp, C.fn.exp_add]
  field_simp
  ring

end special

/-! ### Arguments of `CosIntegral` and `CoshIntegral` -/

/-- `x = 0` is an isolated point. -/
theorem excludedIsolated_var {x : String} {cs : List Cond} {F : Expr} :
    ExcludedIsolatedF I P x cs F [.var x] := by
  intro env _ t _ e he
  obtain rfl := List.mem_singleton.1 he
  simpa [DefinedF, evalF] using eventually_ne_zero_linear 0 one_ne_zero t

theorem arccosh_arg_real (E : Ext ℝ) (A y : ℝ) (hA : 0 < A ∨ A = 0)
    (hy : (Interp.real.withExt E).fnDefined .arccosh y) (h0 : -1 + y ≠ 0) :
    A * 2⁻¹ + (Interp.real.withExt E).fn .arccosh y * 2⁻¹ ∈ Set.Ioi 0 := by
  have h1 : 1 < y := lt_of_le_of_ne hy fun h => h0 (by linarith)
  have h2 : 0 < Real.arcosh y := Real.arcosh_pos h1
  have h3 : 0 ≤ A := hA.elim le_of_lt ge_of_eq
  change 0 < A * 2⁻¹ + Real.arcosh y * 2⁻¹
  positivity

/-- A number off the slit plane is a real number that is not positive. -/
theorem complex_real_of_not_mem {z : ℂ} (h : z ∉ Complex.slitPlane) : ∃ r : ℝ, r ≤ 0 ∧ z = r := by
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  exact ⟨z.re, h.1, Complex.ext rfl (by simpa using h.2)⟩

theorem complex_nonneg {E : Ext ℂ} {A : ℂ} (hA : (Interp.complex.withExt E).lt 0 A ∨ A = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ A = r := by
  rcases hA with ⟨-, h1, h2⟩ | rfl
  · exact ⟨A.re, le_of_lt h2, Complex.ext rfl (by simpa using h1)⟩
  · exact ⟨0, le_rfl, by simp⟩

theorem arccosh_arg_complex (E : Ext ℂ) (A y : ℂ) (hA : (Interp.complex.withExt E).lt 0 A ∨ A = 0)
    (hy : (Interp.complex.withExt E).fnDefined .arccosh y) (_ : -1 + y ≠ 0) :
    A * 2⁻¹ + (Interp.complex.withExt E).fn .arccosh y * 2⁻¹ ∈ Complex.slitPlane := by
  by_contra h
  obtain ⟨r, hr, h1⟩ := complex_real_of_not_mem h
  obtain ⟨s, hs, rfl⟩ := complex_nonneg hA
  have hy : y - 1 ∈ Complex.slitPlane := hy
  have h2 : FnC.arccosh y * 2⁻¹ = ((r - s * 2⁻¹ : ℝ) : ℂ) := by
    push_cast; rw [← h1]; exact (add_sub_cancel_left _ _).symm
  have h3 := complex_sqrt_re hy
  rw [sub_eq_neg_add, (complex_arccosh_half hy).1, h2, complex_sqrt_two, ← Complex.ofReal_sinh,
    ← Complex.ofReal_mul, Complex.ofReal_re] at h3
  have h4 := pos_of_mul_pos_right h3 (Real.sqrt_nonneg 2)
  rw [Real.sinh_pos_iff] at h4
  linarith

theorem arccos_arg_real (E : Ext ℝ) (A y : ℝ) (hA : 0 < A ∨ A = 0)
    (hy : (Interp.real.withExt E).fnDefined .arccos y) (h0 : 1 - y ^ 2 ≠ 0) :
    A * 2⁻¹ + (Interp.real.withExt E).fn .arccos y * 2⁻¹ ∈ Set.Ioi 0 := by
  have hy : -1 ≤ y ∧ y ≤ 1 := hy
  have h1 : y < 1 := lt_of_le_of_ne hy.2 fun h => h0 (by rw [h]; ring)
  have h2 : 0 < Real.arccos y := Real.arccos_pos.2 h1
  have h3 : 0 ≤ A := hA.elim le_of_lt ge_of_eq
  change 0 < A * 2⁻¹ + Real.arccos y * 2⁻¹
  positivity

theorem arccos_arg_complex (E : Ext ℂ) (A y : ℂ) (hA : (Interp.complex.withExt E).lt 0 A ∨ A = 0)
    (hy : (Interp.complex.withExt E).fnDefined .arccos y) (_ : 1 - y ^ 2 ≠ 0) :
    A * 2⁻¹ + (Interp.complex.withExt E).fn .arccos y * 2⁻¹ ∈ Complex.slitPlane := by
  obtain ⟨s, hs, rfl⟩ := complex_nonneg hA
  have h1 := complex_arcsin_re hy
  rw [Complex.mem_slitPlane_iff]
  left
  change 0 < ((s : ℂ) * 2⁻¹ + ((Real.pi : ℂ) / 2 - FnC.arcsin y) * 2⁻¹).re
  rw [show (s : ℂ) * 2⁻¹ + ((Real.pi : ℂ) / 2 - FnC.arcsin y) * 2⁻¹ =
    ((s / 2 + Real.pi / 4 : ℝ) : ℂ) - ((2⁻¹ : ℝ) : ℂ) * FnC.arcsin y by push_cast; ring,
    Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  linarith [h1.2]

theorem arcsin_arg_real (E : Ext ℝ) (c A y : ℝ) (hc : c ^ 2 = 1)
    (hA : Real.pi * 2⁻¹ < A ∨ A = Real.pi * 2⁻¹)
    (hy : (Interp.real.withExt E).fnDefined .arcsin y) (h0 : 1 - y ^ 2 ≠ 0) :
    A * 2⁻¹ + c * ((Interp.real.withExt E).fn .arcsin y * 2⁻¹) ∈ Set.Ioi 0 := by
  have hy : -1 ≤ y ∧ y ≤ 1 := hy
  have h1 : y < 1 := lt_of_le_of_ne hy.2 fun h => h0 (by rw [h]; ring)
  have h2 : -1 < y := lt_of_le_of_ne hy.1 fun h => h0 (by rw [← h]; ring)
  have h3 := Real.neg_pi_div_two_lt_arcsin.2 h2
  have h4 := Real.arcsin_lt_pi_div_two.2 h1
  have h5 : Real.pi * 2⁻¹ ≤ A := hA.elim le_of_lt ge_of_eq
  change 0 < A * 2⁻¹ + c * (Real.arcsin y * 2⁻¹)
  rcases mul_self_eq_one_iff.1 ((pow_two c).symm.trans hc) with rfl | rfl <;> linarith

theorem arcsin_arg_complex (E : Ext ℂ) (c A y : ℂ) (hc : c ^ 2 = 1)
    (hA : (Interp.complex.withExt E).lt ((Interp.complex.withExt E).pi * 2⁻¹) A ∨
      A = (Interp.complex.withExt E).pi * 2⁻¹)
    (hy : (Interp.complex.withExt E).fnDefined .arcsin y) (_ : 1 - y ^ 2 ≠ 0) :
    A * 2⁻¹ + c * ((Interp.complex.withExt E).fn .arcsin y * 2⁻¹) ∈ Complex.slitPlane := by
  have hp : (Interp.complex.withExt E).pi * 2⁻¹ = ((Real.pi / 2 : ℝ) : ℂ) := by
    push_cast; exact (div_eq_mul_inv _ _).symm
  rw [hp] at hA
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, Real.pi / 2 ≤ s ∧ A = s := by
    rcases hA with ⟨-, h1, h2⟩ | rfl
    · have h2 : ((Real.pi / 2 : ℝ) : ℂ).re < A.re := h2
      rw [Complex.ofReal_re] at h2
      exact ⟨A.re, h2.le, Complex.ext rfl (by simpa using h1)⟩
    · exact ⟨_, le_rfl, rfl⟩
  have h1 := complex_arcsin_re hy
  rw [Complex.mem_slitPlane_iff]
  left
  change 0 < ((s : ℂ) * 2⁻¹ + c * (FnC.arcsin y * 2⁻¹)).re
  rcases mul_self_eq_one_iff.1 ((pow_two c).symm.trans hc) with rfl | rfl
  · rw [show (s : ℂ) * 2⁻¹ + 1 * (FnC.arcsin y * 2⁻¹) =
      ((s / 2 : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) * FnC.arcsin y by push_cast; ring,
      Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    linarith [h1.1]
  · rw [show (s : ℂ) * 2⁻¹ + -1 * (FnC.arcsin y * 2⁻¹) =
      ((s / 2 : ℝ) : ℂ) - ((2⁻¹ : ℝ) : ℂ) * FnC.arcsin y by push_cast; ring,
      Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    linarith [h1.2]

/-! ### The square roots in the results -/

theorem HalfCalc.arccosh_roots (C : HalfCalc I P) {y r₁ r₂ : 𝕜} (h : I.fnDefined .arccosh y)
    (h1 : r₁ = -1 + y) (h2 : r₂ = 1 + y) :
    I.rootDefined r₁ 2 ∧ I.rootDefined r₂ 2 ∧
      I.root r₁ 2 = I.root 2 2 * I.fn .sinh (I.fn .arccosh y * 2⁻¹) ∧
      I.root r₂ 2 = I.root 2 2 * I.fn .cosh (I.fn .arccosh y * 2⁻¹) ∧
      I.root r₁ 2 * I.root r₂ 2 = 2 * (I.fn .sinh (I.fn .arccosh y * 2⁻¹) *
        I.fn .cosh (I.fn .arccosh y * 2⁻¹)) := by
  subst h1 h2
  obtain ⟨h1, h2, -⟩ := C.ch.root _ h
  obtain ⟨h3, h4⟩ := C.arccosh_half _ h
  exact ⟨h1, h2, h3, h4, by rw [← C.chv.sinh_arccosh _ h, (C.double _).1.2]⟩

theorem HalfCalc.arccos_roots (C : HalfCalc I P) {y r₁ r₂ r₃ : 𝕜} (h : I.fnDefined .arccos y)
    (h1 : r₁ = 1 - y) (h2 : r₂ = 1 + y) (h3 : r₃ = 1 - y ^ 2) :
    (I.rootDefined r₁ 2 ∧ I.rootDefined r₂ 2 ∧ I.rootDefined r₃ 2) ∧
      I.root r₁ 2 = I.root 2 2 * I.sin (I.fn .arccos y * 2⁻¹) ∧
      I.root r₂ 2 = I.root 2 2 * I.cos (I.fn .arccos y * 2⁻¹) ∧
      I.root r₃ 2 = 2 * (I.sin (I.fn .arccos y * 2⁻¹) * I.cos (I.fn .arccos y * 2⁻¹)) := by
  subst h1 h2 h3
  obtain ⟨h1, h2, h3, h4⟩ := C.arccos_half _ h
  exact ⟨⟨h1, h2, C.inv.arcsin_root _ ((C.inv.arccos_iff _).1 h)⟩, h3, h4,
    by rw [← C.val.sin_arccos _ h, (C.double _).2.2]⟩

theorem HalfCalc.arcsin_root (C : HalfCalc I P) {c y r : 𝕜} (hc : c ^ 2 = 1)
    (h : I.fnDefined .arcsin y) (h1 : r = 1 - y ^ 2) : I.rootDefined r 2 ∧
      I.root r 2 = (I.cos (I.fn .arcsin y * 2⁻¹) + -(c * I.sin (I.fn .arcsin y * 2⁻¹))) *
        (I.cos (I.fn .arcsin y * 2⁻¹) + c * I.sin (I.fn .arcsin y * 2⁻¹)) := by
  subst h1
  refine ⟨C.inv.arcsin_root _ h, ?_⟩
  rw [← C.val.cos_arcsin _ h]
  linear_combination (C.double (I.fn .arcsin y)).2.1 - C.fn.sq (I.fn .arcsin y * 2⁻¹) +
    I.sin (I.fn .arcsin y * 2⁻¹) ^ 2 * hc

/-! ### Combinations that depend on the half angle alone -/

section combinations

variable {a b c k t x K A X u' : 𝕜} {u G₁ G₂ Ci Si Chi Shi : 𝕜 → 𝕜} {DC DS : Set 𝕜}

theorem pow_four_eq (K : PowerCalc I P) (u : 𝕜) : P.pow u 4 = u ^ 4 := by
  simpa using K.pow_int u 4

/-- From `cos (c (A + X))` and `sin (c (A + X))` with `c = ±1` back to `X`. -/
theorem HalfCalc.trig_combinations (C : HalfCalc I P) (hc : c ^ 2 = 1)
    (h1 : HasDerivAt G₁ (K * (I.cos A * I.cos X - I.sin A * I.sin X)) t)
    (h2 : HasDerivAt G₂ (K * (c * (I.sin A * I.cos X + I.cos A * I.sin X))) t) :
    HasDerivAt (fun v => (I.cos A + c * I.sin A) * G₁ v - (I.cos A - c * I.sin A) * G₂ v)
      (K * (I.cos X + -(c * I.sin X))) t ∧
    HasDerivAt (fun v => (I.cos A - c * I.sin A) * G₁ v + (I.cos A + c * I.sin A) * G₂ v)
      (K * (I.cos X + c * I.sin X)) t := by
  have h := C.fn.sq A
  constructor
  · refine ((h1.const_mul _).fun_sub (h2.const_mul _)).congr_deriv ?_
    linear_combination K * (I.cos X - c * I.sin X) * h +
      K * I.sin A * (I.sin A * I.cos X + I.cos A * I.sin X) * hc
  · refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
    linear_combination K * (I.cos X + c * I.sin X) * h +
      K * I.sin A * (I.sin A * I.cos X + I.cos A * I.sin X) * hc

/-- The same for `c = 1`. -/
theorem HalfCalc.trig_combinations_one (C : HalfCalc I P)
    (h1 : HasDerivAt G₁ (K * (I.cos A * I.cos X - I.sin A * I.sin X)) t)
    (h2 : HasDerivAt G₂ (K * (1 * (I.sin A * I.cos X + I.cos A * I.sin X))) t) :
    HasDerivAt (fun v => I.cos A * G₁ v + I.sin A * G₂ v) (K * I.cos X) t ∧
    HasDerivAt (fun v => I.cos A * G₂ v - I.sin A * G₁ v) (K * I.sin X) t := by
  have h := C.fn.sq A
  constructor
  · refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
    linear_combination K * I.cos X * h
  · refine ((h2.const_mul _).fun_sub (h1.const_mul _)).congr_deriv ?_
    linear_combination K * I.sin X * h

/-- The `CosIntegral` and `SinIntegral` terms at `c (a + b x)/(2 b)` with `c = ±1`. -/
theorem HalfCalc.ci_pair (C : HalfCalc I P)
    (si : IntegralCalc I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralCalc I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hb : b ≠ 0) (hc : c ^ 2 = 1) (hu : HasDerivAt u u' t) (hx : u t = a + b * x)
    (h0 : u t ≠ 0) (hD : u t * (c * (b⁻¹ * 2⁻¹)) ∈ DC) :
    HasDerivAt (fun v => Ci (u v * (c * (b⁻¹ * 2⁻¹)))) (u' * (u t)⁻¹ *
      (I.cos (a * (b⁻¹ * 2⁻¹)) * I.cos (x * 2⁻¹) - I.sin (a * (b⁻¹ * 2⁻¹)) * I.sin (x * 2⁻¹))) t ∧
    HasDerivAt (fun v => Si (u v * (c * (b⁻¹ * 2⁻¹)))) (u' * (u t)⁻¹ * (c *
      (I.sin (a * (b⁻¹ * 2⁻¹)) * I.cos (x * 2⁻¹) +
        I.cos (a * (b⁻¹ * 2⁻¹)) * I.sin (x * 2⁻¹)))) t := by
  have hk : c * (b⁻¹ * 2⁻¹) ≠ 0 := mul_ne_zero (by rintro rfl; simp at hc)
    (mul_ne_zero (inv_ne_zero hb) (inv_ne_zero (HalfArc.two_ne C)))
  have h1 := ci.multiple hu hD h0 hk
  have h2 := si.multiple hu (hDS _) h0 hk
  have hz : u t * (c * (b⁻¹ * 2⁻¹)) = c * (a * (b⁻¹ * 2⁻¹) + x * 2⁻¹) := by
    rw [← half_arg hb, hx]; ring
  rw [hz] at h1 h2
  rw [(C.unit_mul hc _).1, C.fn.cos_add] at h1
  rw [(C.unit_mul hc _).2, C.fn.sin_add] at h2
  exact ⟨h1, h2⟩

/-- The `CoshIntegral` and `SinhIntegral` terms at `(a + b x)/(2 b)`. -/
theorem HalfCalc.chi_pair (C : HalfCalc I P)
    (shi : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (hb : b ≠ 0) (hu : HasDerivAt u u' t) (hx : u t = a + b * x)
    (h0 : u t ≠ 0) (hD : u t * (b⁻¹ * 2⁻¹) ∈ DC) :
    HasDerivAt (fun v => I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Chi (u v * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Shi (u v * (b⁻¹ * 2⁻¹)))
      (u' * (u t)⁻¹ * I.fn .cosh (x * 2⁻¹)) t ∧
    HasDerivAt (fun v => I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Shi (u v * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Chi (u v * (b⁻¹ * 2⁻¹)))
      (u' * (u t)⁻¹ * I.fn .sinh (x * 2⁻¹)) t := by
  have hk : b⁻¹ * 2⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hb) (inv_ne_zero (HalfArc.two_ne C))
  have h1 := chi.multiple hu hD h0 hk
  have h2 := shi.multiple hu (hDS _) h0 hk
  have h := C.fn.hsq (a * (b⁻¹ * 2⁻¹))
  rw [hx, half_arg hb, ← hx] at h1 h2
  rw [C.cosh_add] at h1
  rw [C.sinh_add] at h2
  constructor
  · refine ((h1.const_mul _).fun_sub (h2.const_mul _)).congr_deriv ?_
    linear_combination u' * (u t)⁻¹ * I.fn .cosh (x * 2⁻¹) * h
  · refine ((h2.const_mul _).fun_sub (h1.const_mul _)).congr_deriv ?_
    linear_combination u' * (u t)⁻¹ * I.fn .sinh (x * 2⁻¹) * h

/-- The sum and the difference of the two terms of `erf_pair`. -/
theorem erf_combinations {c s K : 𝕜} (h1 : HasDerivAt G₁ (k * K * (c + s)) t)
    (h2 : HasDerivAt G₂ (k * K * (c - s)) t) :
    HasDerivAt (fun v => G₁ v + G₂ v) (2 * k * K * c) t ∧
      HasDerivAt (fun v => G₁ v - G₂ v) (2 * k * K * s) t :=
  ⟨(h1.fun_add h2).congr_deriv (by ring), (h1.fun_sub h2).congr_deriv (by ring)⟩

theorem scaled {G : 𝕜 → 𝕜} {g l m y : 𝕜} (h : HasDerivAt G (m * K * y) t) (hk : l * m = g) :
    HasDerivAt (fun v => l * G v) (g * (K * y)) t :=
  (h.const_mul l).congr_deriv (by rw [← hk]; ring)

theorem scaled' {G : 𝕜 → 𝕜} {g l y : 𝕜} (h : HasDerivAt G (K * y) t) (hk : l = g) :
    HasDerivAt (fun v => l * G v) (g * (K * y)) t := hk ▸ h.const_mul l

theorem unit_inv {d : 𝕜} (hc : c ^ 2 = 1) (hd : d ≠ 0) : (-c * d)⁻¹ = -(c * d⁻¹) := by
  refine inv_eq_of_mul_eq_one_right ?_
  field_simp
  linear_combination hc

/-- `x / (√(2 e d x²) √2)` is a multiple of `p/x`. -/
theorem HalfArc.over_root (C : HalfCalc I P) {e d w v pv : 𝕜} (h : I.root w 2 = I.root 2 2 * pv)
    (hf : v * pv⁻¹ = (e * d)⁻¹ * (pv * v⁻¹)) :
    v * ((I.root w 2)⁻¹ * (I.root 2 2)⁻¹) = 2⁻¹ * (e * d)⁻¹ * (pv * v⁻¹) := by
  have h2 := C.inv.root_sq _ (C.root_pos _ C.two_pos).1
  have h3 : (I.root 2 2)⁻¹ * (I.root 2 2)⁻¹ = 2⁻¹ := by rw [← mul_inv, ← pow_two, h2]
  rw [h, mul_inv]
  linear_combination (v * pv⁻¹) * h3 + 2⁻¹ * hf

end combinations

end OSR.Toolkit
