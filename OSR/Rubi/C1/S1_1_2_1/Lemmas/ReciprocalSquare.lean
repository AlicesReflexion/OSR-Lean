module

public import OSR.Rubi.C1.S1_1_2_1.Stated
public import OSR.Toolkit.AddedTerm
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.EllipticRoot
public import OSR.Toolkit.General
public import OSR.Toolkit.LocalFactor
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LogarithmFactor
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # `1/(a + b x²)` and powers of `a + b x²`

Shared by the proofs of section 1.1.2.1: the values of `fractional_powers/1` at the literal exponents
of the section (`cv_…` over ℂ, `rv_…` over ℝ), the derivatives of `c arctan w`, `c arctanh w` and
`c ½ ln|(1 + w)/(1 - w)|` for `a (1 ± w²) = a + b x²`, and the frame of the variants off the cut
(`holdsFX_reciprocal`). -/

namespace OSR.Rubi.S1_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-! ### Values of `fractional_powers/1` at literal exponents -/

theorem cv_int {E : Ext ℂ} (z : ℂ) (m : ℂ) (k : ℤ) (h : m = k) :
    ((∃ n, (Interp.complex.withExt E).toInt? m = some n ∧ (n < 0 → ¬z = 0)) ∨
      (PowerExt.complexWith E).powDefined z m) ↔ (k < 0 → z ≠ 0) := by
  have e : (Interp.complex.withExt E).toInt? m = some k := (intValue?_eq _ _).2 h
  constructor
  · rintro (⟨n, hn, h1⟩ | h1) hk
    · obtain rfl : k = n := Option.some.inj (e.symm.trans hn)
      exact h1 hk
    · exact h1.elim Complex.slitPlane_ne_zero (·.1)
  · exact fun h1 => .inl ⟨k, e, h1⟩

theorem cv_two {E : Ext ℂ} (z : ℂ) : ((∃ n, (Interp.complex.withExt E).toInt? 2 = some n ∧
    (n < 0 → ¬z = 0)) ∨ (PowerExt.complexWith E).powDefined z 2) ↔ True := by
  rw [cv_int z 2 2 (by norm_num)]; norm_num

theorem cv_four {E : Ext ℂ} (z : ℂ) : ((∃ n, (Interp.complex.withExt E).toInt? 4 = some n ∧
    (n < 0 → ¬z = 0)) ∨ (PowerExt.complexWith E).powDefined z 4) ↔ True := by
  rw [cv_int z 4 4 (by norm_num)]; norm_num

theorem cv_inv {E : Ext ℂ} (z : ℂ) : ((∃ n, (Interp.complex.withExt E).toInt? (-1) = some n ∧
    (n < 0 → ¬z = 0)) ∨ (PowerExt.complexWith E).powDefined z (-1)) ↔ z ≠ 0 := by
  rw [cv_int z (-1) (-1) (by norm_num)]; norm_num

theorem cv_inv' {E : Ext ℂ} (z : ℂ) : ((∃ n, (Interp.complex.withExt E).toInt? (-1) = some n) ∨
    (PowerExt.complexWith E).powDefined z (-1)) ↔ True :=
  iff_true_intro (.inl ⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩)

theorem cv_frac {E : Ext ℂ} (z : ℂ) {m : ℂ} (h : ∀ k : ℤ, m ≠ k) :
    ((∃ n, (Interp.complex.withExt E).toInt? m = some n ∧ (n < 0 → ¬z = 0)) ∨
      (PowerExt.complexWith E).powDefined z m) ↔ z ∈ Complex.slitPlane := by
  constructor
  · rintro (⟨n, hn, -⟩ | h1 | ⟨-, k, hk⟩)
    · exact (h n ((intValue?_eq _ _).1 hn)).elim
    · exact h1
    · exact (h k hk).elim
  · exact fun h1 => .inr (.inl h1)

theorem cv_pow_two {E : Ext ℂ} (z : ℂ) : (PowerExt.complexWith E).pow z 2 = z ^ 2 :=
  Complex.cpow_ofNat z 2

theorem cv_pow_four {E : Ext ℂ} (z : ℂ) : (PowerExt.complexWith E).pow z 4 = z ^ 4 :=
  Complex.cpow_ofNat z 4

theorem cv_pow_inv {E : Ext ℂ} (z : ℂ) : (PowerExt.complexWith E).pow z (-1) = z⁻¹ :=
  Complex.cpow_neg_one z

theorem cv_root {E : Ext ℂ} (z : ℂ) : (Interp.complex.withExt E).rootDefined z 2 ↔
    z ∈ Complex.slitPlane ∨ z = 0 := and_iff_right intValue?_two_complex

theorem cv_root_eq {E : Ext ℂ} (z : ℂ) : (Interp.complex.withExt E).root z 2 = FnC.sqrt z := rfl

theorem frac_ne_int {𝕜 : Type} [RCLike 𝕜] {p n : ℤ} (hn : n ≠ 0) (h : ¬n ∣ p) (k : ℤ) :
    (p : 𝕜) * (n : 𝕜)⁻¹ ≠ k := fun e => h ⟨k, by
  have hn' : (n : 𝕜) ≠ 0 := Int.cast_ne_zero.2 hn
  have : ((p : ℤ) : 𝕜) = ((n * k : ℤ) : 𝕜) := by push_cast; rw [← e]; field_simp
  exact_mod_cast this⟩

theorem sevenths (k : ℤ) : (7 : ℂ) * 6⁻¹ ≠ k := by
  simpa using frac_ne_int (𝕜 := ℂ) (p := 7) (n := 6) (by decide) (by decide) k

theorem two_thirds (k : ℤ) : (2 : ℂ) * 3⁻¹ ≠ k := by
  simpa using frac_ne_int (𝕜 := ℂ) (p := 2) (n := 3) (by decide) (by decide) k

theorem one_third (k : ℤ) : (1 : ℂ) * 3⁻¹ ≠ k := by
  simpa using frac_ne_int (𝕜 := ℂ) (p := 1) (n := 3) (by decide) (by decide) k

theorem inv_mem_slit {z : ℂ} (h : z ∈ Complex.slitPlane) : z⁻¹ ∈ Complex.slitPlane := by
  have hn := Complex.normSq_pos.2 (Complex.slitPlane_ne_zero h)
  rw [Complex.mem_slitPlane_iff] at h ⊢
  rw [Complex.inv_re, Complex.inv_im]
  exact h.imp (fun h => div_pos h hn) fun h => div_ne_zero (neg_ne_zero.2 h) hn.ne'

theorem rv_int {E : Ext ℝ} (z : ℝ) (m : ℝ) (k : ℤ) (h : m = k) :
    ((∃ n, (Interp.real.withExt E).toInt? m = some n ∧ (n < 0 → ¬z = 0)) ∨
      (PowerExt.realWith E).powDefined z m) ↔ (k < 0 → z ≠ 0) := by
  have e : (Interp.real.withExt E).toInt? m = some k := (intValue?_eq _ _).2 h
  constructor
  · rintro (⟨n, hn, h1⟩ | h1) hk
    · obtain rfl : k = n := Option.some.inj (e.symm.trans hn)
      exact h1 hk
    · exact h1.elim ne_of_gt (·.1)
  · exact fun h1 => .inl ⟨k, e, h1⟩

theorem rv_two {E : Ext ℝ} (z : ℝ) : ((∃ n, (Interp.real.withExt E).toInt? 2 = some n ∧
    (n < 0 → ¬z = 0)) ∨ (PowerExt.realWith E).powDefined z 2) ↔ True := by
  rw [rv_int z 2 2 (by norm_num)]; norm_num

theorem rv_inv {E : Ext ℝ} (z : ℝ) : ((∃ n, (Interp.real.withExt E).toInt? (-1) = some n ∧
    (n < 0 → ¬z = 0)) ∨ (PowerExt.realWith E).powDefined z (-1)) ↔ z ≠ 0 := by
  rw [rv_int z (-1) (-1) (by norm_num)]; norm_num

theorem rv_inv' {E : Ext ℝ} (z : ℝ) : ((∃ n, (Interp.real.withExt E).toInt? (-1) = some n) ∨
    (PowerExt.realWith E).powDefined z (-1)) ↔ True :=
  iff_true_intro (.inl ⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩)

theorem rv_frac {E : Ext ℝ} (z : ℝ) {m : ℝ} (h : ∀ k : ℤ, m ≠ k) :
    ((∃ n, (Interp.real.withExt E).toInt? m = some n ∧ (n < 0 → ¬z = 0)) ∨
      (PowerExt.realWith E).powDefined z m) ↔ 0 < z := by
  constructor
  · rintro (⟨n, hn, -⟩ | h1 | ⟨-, k, hk⟩)
    · exact (h n ((intValue?_eq _ _).1 hn)).elim
    · exact h1
    · exact (h k hk).elim
  · exact fun h1 => .inr (.inl h1)

theorem rv_pow_two {E : Ext ℝ} (z : ℝ) : (PowerExt.realWith E).pow z 2 = z ^ 2 := Real.rpow_two z

theorem rv_pow_inv {E : Ext ℝ} (z : ℝ) : (PowerExt.realWith E).pow z (-1) = z⁻¹ :=
  Real.rpow_neg_one z

theorem rv_root {E : Ext ℝ} (z : ℝ) : (Interp.real.withExt E).rootDefined z 2 ↔ 0 ≤ z :=
  and_iff_right intValue?_two_real

theorem rv_root_eq {E : Ext ℝ} (z : ℝ) : (Interp.real.withExt E).root z 2 = √z := rfl

theorem sevenths_real (k : ℤ) : (7 : ℝ) * 6⁻¹ ≠ k := by
  simpa using frac_ne_int (𝕜 := ℝ) (p := 7) (n := 6) (by decide) (by decide) k

theorem two_thirds_real (k : ℤ) : (2 : ℝ) * 3⁻¹ ≠ k := by
  simpa using frac_ne_int (𝕜 := ℝ) (p := 2) (n := 3) (by decide) (by decide) k

theorem one_third_real (k : ℤ) : (1 : ℝ) * 3⁻¹ ≠ k := by
  simpa using frac_ne_int (𝕜 := ℝ) (p := 1) (n := 3) (by decide) (by decide) k

/-- The powers in `rule8`, in terms of `Q = q^(1/6)` and `W = (a/q)^(1/3)`. -/
theorem sixths_real {q w : ℝ} (hq : 0 < q) (hw : 0 < w) : ∃ Q W : ℝ, Q ≠ 0 ∧ W ≠ 0 ∧ w = W ^ 3 ∧
    q ^ (7 * 6⁻¹ : ℝ) = Q ^ 7 ∧ q ^ (2 * 3⁻¹ : ℝ) = Q ^ 4 ∧ √q = Q ^ 3 ∧
    w ^ (2 * 3⁻¹ : ℝ) = W ^ 2 ∧ w ^ (1 * 3⁻¹ : ℝ) = W := by
  refine ⟨q ^ (6⁻¹ : ℝ), w ^ (3⁻¹ : ℝ), (Real.rpow_pos_of_pos hq _).ne',
    (Real.rpow_pos_of_pos hw _).ne', ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  try simp only [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_mul hw.le]
  all_goals norm_num

theorem sixths_complex {q w : ℂ} (hq : q ≠ 0) (hw : w ≠ 0) : ∃ Q W : ℂ, Q ≠ 0 ∧ W ≠ 0 ∧
    w = W ^ 3 ∧ q ^ (7 * 6⁻¹ : ℂ) = Q ^ 7 ∧ q ^ (2 * 3⁻¹ : ℂ) = Q ^ 4 ∧ FnC.sqrt q = Q ^ 3 ∧
    w ^ (2 * 3⁻¹ : ℂ) = W ^ 2 ∧ w ^ (1 * 3⁻¹ : ℂ) = W := by
  refine ⟨q ^ (6⁻¹ : ℂ), w ^ (3⁻¹ : ℂ), by simp [Complex.cpow_eq_zero_iff, hq],
    by simp [Complex.cpow_eq_zero_iff, hw], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  try simp only [FnC.sqrt, ← Complex.cpow_nat_mul]
  all_goals norm_num

/-- `x (a + b x²)^(-1/2)` has the derivative `a (a + b x²)^(-3/2)`. -/
theorem quotient_slope {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b v S : 𝕜} (S0 : S ≠ 0)
    (hS : S ^ 2 = a + b * v ^ 2) :
    1 * S⁻¹ + v * (-(b * (2 * v) * (2 * S)⁻¹) / S ^ 2) = a * (a + b * v ^ 2)⁻¹ * S⁻¹ := by
  have ha : a = S ^ 2 - b * v ^ 2 := by rw [hS]; ring
  rw [← hS]
  field_simp
  rw [ha]
  ring

theorem hasStrictDerivAt_quotient_real {a b v : ℝ} (hq : 0 < a + b * v ^ 2) :
    HasStrictDerivAt (fun v => v * (√(a + b * v ^ 2))⁻¹)
      (a * (a + b * v ^ 2)⁻¹ * (√(a + b * v ^ 2))⁻¹) v := by
  have S0 := (Real.sqrt_pos.2 hq).ne'
  have h := (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).sqrt hq.ne'
  refine ((hasStrictDerivAt_id v).fun_mul ((hasStrictDerivAt_inv S0).comp v h)).congr_deriv ?_
  rw [← quotient_slope S0 (Real.sq_sqrt hq.le)]
  simp [div_eq_mul_inv]
  exact .inl (by ring)

theorem hasStrictDerivAt_quotient_complex {a b v : ℂ} (hq : a + b * v ^ 2 ∈ Complex.slitPlane) :
    HasStrictDerivAt (fun v => v * (FnC.sqrt (a + b * v ^ 2))⁻¹)
      (a * (a + b * v ^ 2)⁻¹ * (FnC.sqrt (a + b * v ^ 2))⁻¹) v := by
  have q0 := Complex.slitPlane_ne_zero hq
  have S2 : FnC.sqrt (a + b * v ^ 2) ^ 2 = a + b * v ^ 2 := by simp [FnC.sqrt]
  have S0 : FnC.sqrt (a + b * v ^ 2) ≠ 0 := fun h0 => q0 (by rw [← S2, h0]; norm_num)
  have h : HasStrictDerivAt (fun v => FnC.sqrt (a + b * v ^ 2)) _ v :=
    (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).cpow_const (c := 2⁻¹) hq
  refine ((hasStrictDerivAt_id v).fun_mul ((hasStrictDerivAt_inv S0).comp v h)).congr_deriv ?_
  rw [← quotient_slope S0 S2, Complex.cpow_sub _ _ q0, Complex.cpow_one]
  change 1 * (FnC.sqrt (a + b * v ^ 2))⁻¹ + v * (-(FnC.sqrt (a + b * v ^ 2) ^ 2)⁻¹ *
    (2⁻¹ * (FnC.sqrt (a + b * v ^ 2) / (a + b * v ^ 2)) * _)) = _
  generalize FnC.sqrt (a + b * v ^ 2) = S at *
  rw [← S2]
  push_cast
  field_simp

/-! ### Factors that are constant near a point -/

/-- `q^m (a/q)^m` is constant near a point where `q` and `a/q` are off the cut. -/
theorem pow_mul_pow_local {q : ℂ → ℂ} {a t : ℂ} (m : ℂ) (hq : ContinuousAt q t)
    (h : ∀ᶠ v in 𝓝 t, q v ∈ Complex.slitPlane ∧ a * (q v)⁻¹ ∈ Complex.slitPlane) :
    ∀ᶠ v in 𝓝 t, q v ^ m * (a * (q v)⁻¹) ^ m = q t ^ m * (a * (q t)⁻¹) ^ m := by
  have ht := h.self_of_nhds
  have q0 := Complex.slitPlane_ne_zero ht.1
  have hexp : ∀ v, q v ∈ Complex.slitPlane ∧ a * (q v)⁻¹ ∈ Complex.slitPlane →
      Complex.exp (Complex.log (q v) + Complex.log (a * (q v)⁻¹)) = a := fun v hv => by
    have h0 := Complex.slitPlane_ne_zero hv.1
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_log (Complex.slitPlane_ne_zero hv.2)]
    field_simp
  have a0 : a ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero ht.2)
  have hc : ContinuousAt (fun v => Complex.log (q v) + Complex.log (a * (q v)⁻¹) -
      (Complex.log (q t) + Complex.log (a * (q t)⁻¹))) t :=
    ((hq.clog ht.1).add ((continuousAt_const.mul (hq.inv₀ q0)).clog ht.2)).sub continuousAt_const
  have := eventually_const_of_exp_eq_one hc (h.mono fun v hv => by
    rw [Complex.exp_sub, hexp v hv, hexp t ht, div_self a0])
  filter_upwards [this, h] with v h1 hv
  have e : Complex.log (q v) + Complex.log (a * (q v)⁻¹) =
      Complex.log (q t) + Complex.log (a * (q t)⁻¹) := by
    simp only [sub_self] at h1
    exact sub_eq_zero.1 h1
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hv.1),
    Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hv.2),
    Complex.cpow_def_of_ne_zero q0, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero ht.2),
    ← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul, e]

theorem not_int_quarter (k : ℤ) : (1 : ℂ) * 4⁻¹ ≠ k := fun h => by
  have h1 : ((1 : ℤ) : ℂ) = ((k * 4 : ℤ) : ℂ) := by push_cast; rw [← h]; norm_num
  have := Int.cast_injective h1
  omega

/-- `√(β v²)/v` is constant near a point where `β v²` is off the cut. -/
theorem sqrt_mul_sq_local {β t : ℂ} (h : β * t ^ 2 ∈ Complex.slitPlane) :
    t ≠ 0 ∧ ∀ᶠ v in 𝓝 t, FnC.sqrt (β * v ^ 2) = FnC.sqrt (β * t ^ 2) * (v / t) := by
  have t0 : t ≠ 0 := by rintro rfl; simp at h
  refine ⟨t0, ?_⟩
  have hc : ContinuousAt (fun v : ℂ => (FnC.sqrt (β * t ^ 2) * (v / t)).re) t := by fun_prop
  have hp : 0 < (FnC.sqrt (β * t ^ 2) * (t / t)).re := by
    rw [div_self t0, mul_one]; exact complexSqrt_re h
  filter_upwards [hc.eventually (lt_mem_nhds hp)] with v hv
  refine complexSqrt_eq hv ?_
  rw [mul_pow, show FnC.sqrt (β * t ^ 2) ^ 2 = β * t ^ 2 by simp [FnC.sqrt]]
  field_simp

theorem slit_one_add {r : ℝ} {q : ℂ} (hr : 0 < r) (h : q ∈ Complex.slitPlane) :
    1 + q / r ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at h ⊢
  simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, Complex.add_im,
    Complex.one_im, zero_add, Complex.div_ofReal_im, ne_eq, div_eq_zero_iff, hr.ne', or_false]
  exact h.imp (fun h => by positivity) id

/-! ### Logarithms, `arctan` and `arctanh` -/

theorem arctan_consts_pos {a b : ℝ} (h : 0 < a * b⁻¹) (hab : 0 < a ∨ 0 < b) : 0 < a ∧ 0 < b := by
  rw [← div_eq_mul_inv] at h
  rcases div_pos_iff.1 h with h | h
  · exact h
  · rcases hab with h' | h' <;> linarith [h.1, h.2]

theorem not_continuousAt_arctan : ¬ ContinuousAt Complex.arctan (2 * Complex.I) := by
  intro h
  refine not_continuous_clog (fun _ l => -Complex.I / 2 * (l - Real.log 3)) (by fun_prop) ?_ ?_
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith [Real.pi_pos]
  have hd : (1 + (-1 : ℂ) / 3) ≠ 0 := by norm_num
  have hz : ContinuousAt (fun w : ℂ => -Complex.I * (w / 3 - 1) / (1 + w / 3)) (-1) := by
    fun_prop (disch := exact hd)
  have hc : ContinuousAt (fun w : ℂ => Complex.arctan (-Complex.I * (w / 3 - 1) / (1 + w / 3)))
      (-1) := by
    refine ContinuousAt.comp (g := Complex.arctan) ?_ hz
    convert h using 1
    norm_num
    ring
  refine hc.congr ?_
  have h1 : ∀ᶠ w : ℂ in 𝓝 (-1), 1 + w / 3 ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) hd
  filter_upwards [h1, eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with w hw h0
  have e : (1 + -Complex.I * (w / 3 - 1) / (1 + w / 3) * Complex.I) /
      (1 - -Complex.I * (w / 3 - 1) / (1 + w / 3) * Complex.I) = ((3⁻¹ : ℝ) : ℂ) * w := by
    have e1 : 1 + -Complex.I * (w / 3 - 1) / (1 + w / 3) * Complex.I = 2 * w / 3 / (1 + w / 3) := by
      rw [eq_div_iff hw, add_mul, mul_right_comm, div_mul_cancel₀ _ hw]
      linear_combination (-(w / 3 - 1)) * Complex.I_sq
    have e2 : 1 - -Complex.I * (w / 3 - 1) / (1 + w / 3) * Complex.I = 2 / (1 + w / 3) := by
      rw [eq_div_iff hw, sub_mul, mul_right_comm, div_mul_cancel₀ _ hw]
      linear_combination (w / 3 - 1) * Complex.I_sq
    rw [e1, e2, div_div_div_cancel_right₀ hw]
    push_cast
    ring
  rw [Complex.arctan, e, Complex.log_ofReal_mul (by norm_num) h0, Real.log_inv]
  push_cast
  ring

theorem hasDerivAt_log_ratio {w w' t : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f w' t) (hw : f t = w)
    (h : 1 - w ^ 2 ≠ 0) :
    HasDerivAt (fun v => 2⁻¹ * Real.log |(1 + f v) * (1 + -f v)⁻¹|) ((1 - w ^ 2)⁻¹ * w') t := by
  subst hw
  have h12 : (1 + f t) * (1 + -f t) ≠ 0 := by convert h using 1; ring
  have h1 := left_ne_zero_of_mul h12
  have h2 := right_ne_zero_of_mul h12
  simp only [Real.log_abs]
  refine ((((hf.const_add 1).mul ((hf.neg.const_add 1).inv h2)).log
    (mul_ne_zero h1 (inv_ne_zero h2))).const_mul 2⁻¹).congr_deriv ?_
  rw [show 1 - f t ^ 2 = (1 + f t) * (1 + -f t) by ring]
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.neg_apply]
  field_simp
  ring

/-- `½ ln|(1 + w)/(1 - w)|`: over ℝ it has the derivative of `arctanh w` on both sides of
`w = ±1`. -/
def logRatio (w : Expr) : Expr :=
  .app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) w)
    (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) w)) (.int (-1))))))

/-- The derivative of `c · ½ ln|(1 + f)/(1 - f)|`, for `a (1 - f²) = a + b v²` and `c f' = 1/a`. -/
theorem logRatio_core {a b c f' t : ℝ} {f : ℝ → ℝ} 
    (e : ∀ v, a * (1 - f v ^ 2) = a + b * v ^ 2) (hf : HasDerivAt f f' t) (hc : c * f' = a⁻¹)
    (h : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ≠ 0) :
    (∀ᶠ v in 𝓝 t, 1 + -f v ≠ 0 ∧ 0 < |(1 + f v) * (1 + -f v)⁻¹|) ∧
      HasDerivAt (fun v => c * (2⁻¹ * Real.log |(1 + f v) * (1 + -f v)⁻¹|))
        (a + b * t ^ 2)⁻¹ t := by
  have h1 : ∀ v, a + b * v ^ 2 ≠ 0 → 1 - f v ^ 2 ≠ 0 := fun v hv h0 => hv (by
    rw [← e, h0, mul_zero])
  refine ⟨h.mono fun v hv => ?_, ?_⟩
  · have h2 : (1 + f v) * (1 + -f v) ≠ 0 := by convert h1 v hv using 1; ring
    have h3 := right_ne_zero_of_mul h2
    exact ⟨h3, abs_pos.2 (mul_ne_zero (left_ne_zero_of_mul h2) (inv_ne_zero h3))⟩
  · refine ((hasDerivAt_log_ratio hf rfl (h1 t h.self_of_nhds)).const_mul c).congr_deriv ?_
    rw [← e t, mul_inv, ← hc]
    ring

theorem signs_of_neg {a b : ℝ} (h : a * b⁻¹ < 0) (hab : 0 < a ∨ b < 0) : 0 < a ∧ b < 0 := by
  rw [← div_eq_mul_inv, div_neg_iff] at h
  rcases h with h | h
  · exact h
  · rcases hab with h' | h' <;> linarith [h.1, h.2]

/-! ### Variants off the branch cut -/

/-- `1 + b x²/a` -/
def cutArg : Expr := .app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
  (.pow (.var "a") (.int (-1))))

theorem holdsFX_reciprocal {r : CRule} (hs : r.shape = .antideriv) (hx : r.x = "x")
    (he : r.excluded = []) (hb : r.body = rule10.body) (ho : r.offCutComplex = [cutArg])
    (ha : .ne (.var "a") (.int 0) ∈ r.conditions) (hb' : .ne (.var "b") (.int 0) ∈ r.conditions)
    (h : ∀ (E : Ext ℂ) (env : String → ℂ), (∀ c ∈ r.conditions,
      CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) → env "a" ≠ 0 → env "b" ≠ 0 →
      ∀ t, (∀ᶠ v in 𝓝 t, 1 + env "b" * v ^ 2 * (env "a")⁻¹ ∈ Complex.slitPlane) →
        (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env "x" v) r.result) ∧
        HasDerivAt (fun v => evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env "x" v) r.result) (env "a" + env "b" * t ^ 2)⁻¹ t) :
    CRule.HoldsFX [] r .complex := by
  refine ⟨by simp [Supported], fun E _ => ?_⟩
  rw [ho]
  refine ⟨?_, ?_⟩
  · rw [hx, hb]
    refine cutThin_of_varies fun env hc t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have a0 := ne_of_condF hc "a" ha
    have b0 := ne_of_condF hc "b" hb'
    refine ⟨.of_forall fun v => ?_, (varies_one_add_mul_sq_mul_inv a0 b0).congr fun v => ?_⟩
    · slope_values [cutArg]
      simp only [cv_two, cv_inv]
      exact ⟨trivial, a0⟩
    · slope_values [cutArg]
      simp only [cv_pow_two, cv_pow_inv]
  · simp only [CRule.HoldsShapeF, CRule.offCut, he, CRule.HoldsShapeOfF, hs, hx, hb]
    refine antiderivHoldsUnderF_cutAway half_complex fun env hc t ht => ?_
    have a0 := ne_of_condF hc "a" ha
    have b0 := ne_of_condF hc "b" hb'
    have := h E env hc a0 b0 t (ht.mono fun v hv => by
      have := (hv.2 _ (List.mem_singleton.2 rfl)).2
      slope_values [cutArg] at this
      simpa only [cv_pow_two, cv_pow_inv] using this)
    refine ⟨this.1, this.2.congr_deriv ?_⟩
    slope_values [rule10]
    simp only [cv_pow_two, cv_pow_inv, one_mul]

theorem arctan_core {a b c f' t : ℂ} {f : ℂ → ℂ} (a0 : a ≠ 0)
    (e : ∀ v, a * (1 + f v ^ 2) = a + b * v ^ 2) (hf : HasDerivAt f f' t) (hc : c * f' = a⁻¹)
    (h : ∀ᶠ v in 𝓝 t, 1 + b * v ^ 2 * a⁻¹ ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, f v ≠ Complex.I ∧ f v ≠ -Complex.I) ∧
      HasDerivAt (fun v => c * Complex.arctan (f v)) (a + b * t ^ 2)⁻¹ t := by
  have h1 : ∀ v, 1 + b * v ^ 2 * a⁻¹ = 1 + f v ^ 2 := fun v => by
    have := e v
    field_simp
    linear_combination -this
  simp only [h1] at h
  refine ⟨h.mono fun v hv => ⟨fun h0 => ?_, fun h0 => ?_⟩, ?_⟩
  · rw [h0] at hv; simp at hv
  · rw [h0] at hv; simp at hv
  · refine (((hasDerivAt_arctan_complex h.self_of_nhds).comp t hf).const_mul c).congr_deriv ?_
    rw [← e t, mul_inv, ← hc]
    ring

theorem arctanh_core {a b c f' t : ℂ} {f : ℂ → ℂ} (a0 : a ≠ 0)
    (e : ∀ v, a * (1 - f v ^ 2) = a + b * v ^ 2) (hf : HasDerivAt f f' t) (hc : c * f' = a⁻¹)
    (h : ∀ᶠ v in 𝓝 t, 1 + b * v ^ 2 * a⁻¹ ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, 1 + f v ∈ Complex.slitPlane ∧ 1 - f v ∈ Complex.slitPlane) ∧
      HasDerivAt (fun v => c * FnC.arctanh (f v)) (a + b * t ^ 2)⁻¹ t := by
  have h1 : ∀ v, 1 + b * v ^ 2 * a⁻¹ = (1 - (1 : ℝ) * f v) * (1 + (1 : ℝ) * f v) := fun v => by
    have := e v
    push_cast
    field_simp
    linear_combination -this
  simp only [h1] at h
  have h2 : ∀ᶠ v in 𝓝 t, 1 + f v ∈ Complex.slitPlane ∧ 1 - f v ∈ Complex.slitPlane :=
    h.mono fun v hv => by simpa using (slit_factors one_pos one_pos hv).symm
  refine ⟨h2, ?_⟩
  refine (((InvCalc.complex.arctanh _ h2.self_of_nhds).comp t hf).const_mul c).congr_deriv ?_
  rw [← e t, mul_inv, ← hc]
  ring

/-- A positive number over ℂ has a square root that is not zero. -/
theorem pos_root {z : ℂ} (h : z.im = 0 ∧ 0 < z.re) :
    z ∈ Complex.slitPlane ∧ FnC.sqrt z ≠ 0 ∧ FnC.sqrt z ^ 2 = z := by
  have h1 : z ∈ Complex.slitPlane := .inl h.2
  have h2 : FnC.sqrt z ^ 2 = z := by simp [FnC.sqrt]
  exact ⟨h1, fun h0 => Complex.slitPlane_ne_zero h1 (by rw [← h2, h0]; norm_num), h2⟩

theorem cv_signs {a b : ℂ} (h : (a * b⁻¹).im = 0 ∧ 0 < (a * b⁻¹).re) (b0 : b ≠ 0)
    (hab : (a.im = 0 ∧ 0 < a.re) ∨ (b.im = 0 ∧ 0 < b.re)) :
    (a.im = 0 ∧ 0 < a.re) ∧ (b.im = 0 ∧ 0 < b.re) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, a * b⁻¹ = r := ⟨_, Complex.ext rfl h.1⟩
  have hr0 : 0 < r := by simpa [hr] using h.2
  have e : a = r * b := by rw [← hr]; field_simp
  subst e
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, sub_zero, mul_eq_zero, hr0.ne', false_or, mul_pos_iff_of_pos_left hr0] at hab ⊢
  tauto

theorem cv_pos {E : Ext ℂ} (z : ℂ) :
    (Interp.complex.withExt E).lt 0 z ↔ z.im = 0 ∧ 0 < z.re := and_iff_right rfl

theorem cv_neg {E : Ext ℂ} (z : ℂ) :
    (Interp.complex.withExt E).lt z 0 ↔ (-1 * z).im = 0 ∧ 0 < (-1 * z).re := by
  change _ ∧ _ ∧ _ ↔ _
  simp

end OSR.Rubi.S1_1_2_1
