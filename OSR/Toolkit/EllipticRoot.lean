module

public import OSR.Toolkit.MathlibImports
public import OSR.FractionalPower.Functions
public import OSR.HeadSemantics

@[expose] public section
noncomputable section

/-! # The square roots in elliptic integrands

`EllipticRoot I P` collects what the proofs use about the square root of an interpretation, beyond
`InvCalc`, so that one proof serves ℝ and ℂ. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Facts about the square root of an interpretation, beyond those of `InvCalc`. -/
structure EllipticRoot (I : Interp 𝕜) (P : PowerExt I) : Prop where
  sq : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u
  pos : ∀ d, I.lt 0 d → I.rootDefined d 2 ∧ d ≠ 0
  mul : ∀ d u, I.lt 0 d → I.rootDefined (d * u) 2 →
    I.rootDefined u 2 ∧ I.root (d * u) 2 = I.root d 2 * I.root u 2
  /-- The square root is not defined all around `0`. -/
  zero : ¬ ∀ᶠ z in 𝓝 (0 : 𝕜), I.rootDefined z 2
  root_sq : ∀ u, I.rootDefined u 2 → u ≠ 0 → I.root u 2 = P.pow u 4⁻¹ ^ 2
  /-- `√√u = u^(1/4)`. -/
  quarter : ∀ u, I.rootDefined u 2 → u ≠ 0 → I.root (I.root u 2) 2 = P.pow u 4⁻¹
  quarter_inv : ∀ u, I.rootDefined u 2 → u ≠ 0 → I.root (I.root u 2)⁻¹ 2 = (P.pow u 4⁻¹)⁻¹
  /-- Where the power `n/4`, `n` odd, is defined, so is the square root. -/
  of_quarter : ∀ u (n : ℤ), n % 2 = 1 → P.powDefined u (n * 4⁻¹) → I.rootDefined u 2
  not_quarter : ∀ n k : ℤ, n % 2 = 1 → I.toInt? (n * 4⁻¹) ≠ some k
  defined : ∀ u p, I.rootDefined u 2 → u ≠ 0 → P.powDefined u p
  two_ne : (2 : 𝕜) ≠ 0
  one_pos : I.lt 0 1
  root_one : I.root 1 2 = 1
  neg_pos : ∀ c, I.lt c 0 → I.lt 0 (-c)

/-- A radicand that is not constant near `t` to first order has no zero where its root is defined
all around. -/
theorem EllipticRoot.radicand_ne {I : Interp 𝕜} {P : PowerExt I} [CompleteSpace 𝕜]
    (R : EllipticRoot I P) {f : 𝕜 → 𝕜} {f' t : 𝕜} (hd : HasStrictDerivAt f f' t) (h0 : f' ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (f v) 2) : f t ≠ 0 := by
  intro hf
  refine R.zero ?_
  rw [← hf, ← hd.map_nhds_eq h0]
  exact h

theorem EllipticRoot.root_ne {I : Interp 𝕜} {P : PowerExt I} (R : EllipticRoot I P) {u : 𝕜}
    (h : I.rootDefined u 2) (h0 : u ≠ 0) : I.root u 2 ≠ 0 := fun hr => h0 (by
  rw [← R.sq u h, hr]; ring)

/-- The powers with exponent `n/4`, in terms of `s = u^(1/4)`. -/
theorem EllipticRoot.quarters {I : Interp 𝕜} {P : PowerExt I} (R : EllipticRoot I P)
    (A : PowerAlg I P) {u : 𝕜} (h : I.rootDefined u 2) (h0 : u ≠ 0) :
    ∃ s, s ≠ 0 ∧ I.root u 2 = s ^ 2 ∧ I.root (I.root u 2) 2 = s ∧ I.root (I.root u 2)⁻¹ 2 = s⁻¹ ∧
      u = s ^ 4 ∧ ∀ n : ℤ, P.pow u (n * 4⁻¹) = s ^ n := by
  have hd := R.defined u 4⁻¹ h h0
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  have h4 : (4 : 𝕜) ≠ 0 := by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hn : ∀ n : ℤ, P.pow u (n * 4⁻¹) = P.pow u 4⁻¹ ^ n := fun n => by
    rw [mul_comm]; exact (A.mul_int u 4⁻¹ n hd).2
  have hroot : I.root u 2 = P.pow u 4⁻¹ ^ 2 := R.root_sq u h h0
  refine ⟨_, A.ne_zero _ _ hd, hroot, R.quarter u h h0, R.quarter_inv u h h0, ?_, hn⟩
  calc u = I.root u 2 ^ 2 := (R.sq u h).symm
    _ = _ := by rw [hroot]; ring

/-- A power with exponent `n/4`, `n` odd, of a positive multiple of `u`. -/
theorem EllipticRoot.split_quarter {I : Interp 𝕜} {P : PowerExt I} (R : EllipticRoot I P)
    (K : PowerCalc I P) (A : PowerAlg I P) {a u : 𝕜} {n : ℤ} (hn : n % 2 = 1) (ha : I.lt 0 a)
    (h : P.powDefined (a * u) (n * 4⁻¹)) :
    I.rootDefined u 2 ∧ u ≠ 0 ∧ P.powDefined a (n * 4⁻¹) ∧ P.pow a (n * 4⁻¹) ≠ 0 ∧
      P.pow (a * u) (n * 4⁻¹) = P.pow a (n * 4⁻¹) * P.pow u (n * 4⁻¹) := by
  have hu := (R.mul a u ha (R.of_quarter _ n hn h)).1
  have h0 := right_ne_zero_of_mul (K.ne_zero _ _ h)
  obtain ⟨h1, h2⟩ := A.mul_base a u _ (Or.inr ha) h (R.defined u _ hu h0)
  exact ⟨hu, h0, h1, A.ne_zero _ _ h1, h2⟩

theorem intValue?_two_real : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem intValue?_two_complex : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem intValue?_neg_one_real : intValue? (-1 : ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

theorem intValue?_neg_one_complex : intValue? (-1 : ℂ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

theorem EllipticRoot.real (E : Ext ℝ) :
    EllipticRoot (Interp.real.withExt E) (PowerExt.realWith E) where
  sq _ h := Real.sq_sqrt h.2
  pos d hd := ⟨⟨intValue?_two_real, le_of_lt hd⟩, ne_of_gt hd⟩
  mul d u hd h := ⟨⟨intValue?_two_real, nonneg_of_mul_nonneg_right h.2 hd⟩, Real.sqrt_mul (le_of_lt hd) u⟩
  zero h := by
    obtain ⟨x, hx, hx0⟩ := (h.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0))).and
      self_mem_nhdsWithin |>.exists
    exact absurd hx.2 (not_le.2 hx0)
  root_sq u h _ := by
    change √u = (u ^ (4⁻¹ : ℝ)) ^ 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h.2]
    norm_num
  quarter u h _ := by
    change √√u = u ^ (4⁻¹ : ℝ)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h.2]
    norm_num
  quarter_inv u h _ := by
    change √(√u)⁻¹ = (u ^ (4⁻¹ : ℝ))⁻¹
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h.2]
    norm_num
  of_quarter u n hn h := by
    rcases h with h | ⟨-, k, hk⟩
    · exact ⟨intValue?_two_real, h.le⟩
    · exfalso
      have : (n : ℝ) = (4 * k : ℤ) := by push_cast; linarith
      have : n = 4 * k := by exact_mod_cast this
      omega
  not_quarter n k hn h := by
    have h := (intValue?_eq _ _).1 h
    have : (n : ℝ) = (4 * k : ℤ) := by push_cast; linarith
    have : n = 4 * k := by exact_mod_cast this
    omega
  defined u p h h0 := Or.inl (lt_of_le_of_ne h.2 (Ne.symm h0))
  two_ne := two_ne_zero
  one_pos := zero_lt_one
  root_one := Real.sqrt_one
  neg_pos _ h := _root_.neg_pos.2 h

private theorem complex_pos {d : ℂ} {E : Ext ℂ} (h : (Interp.complex.withExt E).lt 0 d) :
    ∃ r : ℝ, 0 < r ∧ d = r :=
  ⟨d.re, by simpa using h.2.2, Complex.ext (by simp) (by simpa using h.2.1)⟩

theorem rootDefined_ne {E : Ext ℂ} {u : ℂ}
    (h : (Interp.complex.withExt E).rootDefined u 2) (h0 : u ≠ 0) : u ∈ Complex.slitPlane :=
  h.2.resolve_right h0

theorem sqrt_pos_re {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (FnC.sqrt z).re := by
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

private theorem sqrt_sq (z : ℂ) : FnC.sqrt z ^ 2 = z := by simp [FnC.sqrt]

/-- A number with positive real part is the square root of its square. -/
theorem sqrt_eq {z w : ℂ} (hw : 0 < w.re) (h : w ^ 2 = z) : FnC.sqrt z = w := by
  rw [← h]; exact Complex.sq_cpow_two_inv hw

theorem EllipticRoot.complex (E : Ext ℂ) :
    EllipticRoot (Interp.complex.withExt E) (PowerExt.complexWith E) := by
  have h4 : ∀ u : ℂ, u ≠ 0 → (u ^ (4⁻¹ : ℂ)) ^ 2 = FnC.sqrt u := fun u hu => by
    rw [FnC.sqrt, ← Complex.cpow_nat_mul]
    norm_num
  have hre : ∀ u : ℂ, u ∈ Complex.slitPlane → 0 < (u ^ (4⁻¹ : ℂ)).re := fun u hu => by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu), Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h1 := Complex.neg_pi_lt_arg u
    have h2 := Complex.arg_le_pi u
    have : (Complex.log u * 4⁻¹).im = Complex.arg u / 4 := by
      rw [show (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal,
        Complex.log_im]
      ring
    rw [this]
    constructor <;> linarith [Real.pi_pos]
  refine ⟨fun u _ => sqrt_sq u, fun d hd => ?_, fun d u hd h => ?_, fun h => ?_,
    fun u _ h0 => (h4 u h0).symm, fun u h h0 => ?_,
    fun u h h0 => ?_, fun u n hn h => ?_, fun n k hn h => ?_,
    fun u p h h0 => Or.inl (rootDefined_ne h h0), two_ne_zero, ?_, ?_,
    fun c hc => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := complex_pos hd
    exact ⟨⟨intValue?_two_complex, Or.inl (Complex.ofReal_mem_slitPlane.2 hr)⟩, by exact_mod_cast hr.ne'⟩
  · obtain ⟨r, hr, rfl⟩ := complex_pos hd
    rcases eq_or_ne u 0 with rfl | hu
    · refine ⟨⟨intValue?_two_complex, Or.inr rfl⟩, ?_⟩
      change FnC.sqrt _ = FnC.sqrt _ * FnC.sqrt _
      simp [FnC.sqrt]
    · have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hs := rootDefined_ne h (mul_ne_zero hrc hu)
      refine ⟨⟨intValue?_two_complex, Or.inl ?_⟩, ?_⟩
      · rw [Complex.mem_slitPlane_iff] at hs ⊢
        simpa [hr, hr.ne'] using hs
      · change (_ : ℂ) ^ _ = _ ^ _ * _ ^ _
        rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrc hu), Complex.cpow_def_of_ne_zero hrc,
          Complex.cpow_def_of_ne_zero hu, Complex.log_ofReal_mul hr hu, ← Complex.exp_add,
          Complex.ofReal_log hr.le]
        ring_nf
  · have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 0) (𝓝 0) := by
      have := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨x, hx, hx0⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
    have hx0 : x < 0 := hx0
    have := rootDefined_ne hx (by exact_mod_cast hx0.ne)
    rw [Complex.ofReal_mem_slitPlane] at this
    exact absurd this (not_lt.2 hx0.le)
  · exact sqrt_eq (hre u (rootDefined_ne h h0)) (h4 u h0)
  · refine sqrt_eq ?_ ?_
    · have := hre u (rootDefined_ne h h0)
      rw [Complex.inv_re]
      exact div_pos this (Complex.normSq_pos.2 fun h => by
        change u ^ (4⁻¹ : ℂ) = 0 at h
        rw [h] at this; exact lt_irrefl _ this)
    · rw [inv_pow]
      exact congrArg _ (h4 u h0)
  · rcases h with h | ⟨-, k, hk⟩
    · exact ⟨intValue?_two_complex, Or.inl h⟩
    · exfalso
      have : (n : ℂ) = (4 * k : ℤ) := by push_cast; linear_combination 4 * hk
      have : n = 4 * k := by exact_mod_cast this
      omega
  · have h := (intValue?_eq _ _).1 h
    have : (n : ℂ) = (4 * k : ℤ) := by push_cast; linear_combination 4 * h
    have : n = 4 * k := by exact_mod_cast this
    omega
  · simp [Interp.withExt, Interp.complex]
  · simp [Interp.withExt, Interp.complex, FnC.sqrt]
  · obtain ⟨h1, h2, h3⟩ := hc
    exact ⟨h2, by simpa using h1, by simpa using h3⟩

end

end OSR.Toolkit
