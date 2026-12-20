module

public import OSR.FractionalPower.Toolkit

@[expose] public section

/-! # Calculus facts about the elementary functions, stated once for both domains

`FunCalc I` collects the derivatives and identities of the trigonometric, exponential and
hyperbolic functions of an interpretation, `LogCalc I` those of the logarithm, `PowerAlg I P` the
laws for products of powers, and `OrdCalc I` the order facts. Proofs under `fractional_powers/1`
use them together with `PowerCalc`, so that one proof serves every domain in which the facts hold. -/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Derivatives and identities of the trigonometric, exponential and hyperbolic functions. -/
structure FunCalc (I : Interp 𝕜) : Prop where
  sin : ∀ u, HasDerivAt I.sin (I.cos u) u
  cos : ∀ u, HasDerivAt I.cos (-I.sin u) u
  sq : ∀ u, I.sin u ^ 2 + I.cos u ^ 2 = 1
  cos_two : ∀ u, I.cos (2 * u) = 1 - 2 * I.sin u ^ 2
  sin_two : ∀ u, I.sin (2 * u) = 2 * I.sin u * I.cos u
  sin_add : ∀ u v, I.sin (u + v) = I.sin u * I.cos v + I.cos u * I.sin v
  cos_add : ∀ u v, I.cos (u + v) = I.cos u * I.cos v - I.sin u * I.sin v
  tan_eq : ∀ u, I.tan u = I.sin u * (I.cos u)⁻¹
  cot_eq : ∀ u, I.fn .cot u = I.cos u * (I.sin u)⁻¹
  sec_eq : ∀ u, I.fn .sec u = (I.cos u)⁻¹
  csc_eq : ∀ u, I.fn .csc u = (I.sin u)⁻¹
  tan_ne : ∀ u, I.tanDefined u → I.cos u ≠ 0
  sec_ne : ∀ u, I.fnDefined .sec u → I.cos u ≠ 0
  cot_ne : ∀ u, I.fnDefined .cot u → I.sin u ≠ 0
  csc_ne : ∀ u, I.fnDefined .csc u → I.sin u ≠ 0
  tan_of : ∀ u, I.cos u ≠ 0 → I.tanDefined u
  sec_of : ∀ u, I.cos u ≠ 0 → I.fnDefined .sec u
  cot_of : ∀ u, I.sin u ≠ 0 → I.fnDefined .cot u
  csc_of : ∀ u, I.sin u ≠ 0 → I.fnDefined .csc u
  exp : ∀ u, HasDerivAt I.exp (I.exp u) u
  exp_ne : ∀ u, I.exp u ≠ 0
  exp_add : ∀ u v, I.exp (u + v) = I.exp u * I.exp v
  sinh : ∀ u, HasDerivAt (I.fn .sinh) (I.fn .cosh u) u
  cosh : ∀ u, HasDerivAt (I.fn .cosh) (I.fn .sinh u) u
  hsq : ∀ u, I.fn .cosh u ^ 2 = 1 + I.fn .sinh u ^ 2
  sinh_def : ∀ u, I.fnDefined .sinh u
  cosh_def : ∀ u, I.fnDefined .cosh u
  half : (2 : 𝕜)⁻¹ * 2 = 1
  sinh_exp : ∀ u, I.fn .sinh u = (I.exp u - (I.exp u)⁻¹) * 2⁻¹
  cosh_exp : ∀ u, I.fn .cosh u = (I.exp u + (I.exp u)⁻¹) * 2⁻¹
  exp_neg : ∀ u, I.exp (-u) = (I.exp u)⁻¹
  tanh_eq : ∀ u, I.fn .tanh u = I.fn .sinh u * (I.fn .cosh u)⁻¹
  coth_eq : ∀ u, I.fn .coth u = I.fn .cosh u * (I.fn .sinh u)⁻¹
  sech_eq : ∀ u, I.fn .sech u = (I.fn .cosh u)⁻¹
  csch_eq : ∀ u, I.fn .csch u = (I.fn .sinh u)⁻¹
  tanh_ne : ∀ u, I.fnDefined .tanh u → I.fn .cosh u ≠ 0
  sech_ne : ∀ u, I.fnDefined .sech u → I.fn .cosh u ≠ 0
  coth_ne : ∀ u, I.fnDefined .coth u → I.fn .sinh u ≠ 0
  csch_ne : ∀ u, I.fnDefined .csch u → I.fn .sinh u ≠ 0
  tanh_of : ∀ u, I.fn .cosh u ≠ 0 → I.fnDefined .tanh u
  sech_of : ∀ u, I.fn .cosh u ≠ 0 → I.fnDefined .sech u
  coth_of : ∀ u, I.fn .sinh u ≠ 0 → I.fnDefined .coth u
  csch_of : ∀ u, I.fn .sinh u ≠ 0 → I.fnDefined .csch u

/-- The derivative of the logarithm where it is defined. -/
structure LogCalc (I : Interp 𝕜) : Prop where
  ln : ∀ u, I.lnDefined u → HasDerivAt I.ln u⁻¹ u
  ln_ne : ∀ u, I.lnDefined u → u ≠ 0
  nhds : ∀ u, I.lnDefined u → ∀ᶠ w in 𝓝 u, I.lnDefined w

/-- Laws for two powers of one base, where both are defined. -/
structure PowerAlg (I : Interp 𝕜) (P : PowerExt I) : Prop where
  add : ∀ u p q, P.powDefined u p → P.powDefined u q →
    P.powDefined u (p + q) ∧ P.pow u (p + q) = P.pow u p * P.pow u q
  mul_int : ∀ u p (k : ℤ), P.powDefined u p →
    P.powDefined u (p * k) ∧ P.pow u (p * k) = P.pow u p ^ k
  ne_zero : ∀ u p, P.powDefined u p → P.pow u p ≠ 0
  mul_base : ∀ e u p : 𝕜, ((∃ k : ℤ, p = k) ∨ I.lt 0 e) → P.powDefined (e * u) p →
    P.powDefined u p →
    P.powDefined e p ∧ P.pow (e * u) p = P.pow e p * P.pow u p
  const_base : ∀ F p, I.lnDefined F → HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p

/-- A power whose exponent is an integer combination of two exponents and `1`. -/
theorem PowerAlg.combo {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P)
    {u p q : 𝕜}
    (i j k : ℤ) (e : 𝕜) (hp : P.powDefined u p) (hq : P.powDefined u q)
    (he : e = p * i + q * j + k) :
    P.powDefined u e ∧ P.pow u e = P.pow u p ^ i * P.pow u q ^ j * u ^ k := by
  obtain ⟨h1, e1⟩ := A.mul_int u p i hp
  obtain ⟨h2, e2⟩ := A.mul_int u q j hq
  obtain ⟨h3, e3⟩ := A.add u _ _ h1 h2
  refine ⟨K.defined_of_eq k h3 he, ?_⟩
  rw [K.pow_eq k (K.ne_zero _ _ hp) he, e3, e1, e2]

/-- A root of a power, for the substitution `u = x ^ n` with `n⁻¹` an integer. -/
theorem PowerAlg.root {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P)
    {u n e : 𝕜}
    (hu : P.powDefined u n) (hn : n ≠ 0) (hk : ∃ k, I.toInt? n⁻¹ = some k)
    (he : e = n⁻¹ + -1) :
    P.powDefined (P.pow u n) e ∧ P.pow (P.pow u n) e = u * (P.pow u n)⁻¹ := by
  obtain ⟨k, hk⟩ := hk
  have hk := (I.toInt?_eq _ _).1 hk
  have h0 := A.ne_zero _ _ hu
  have e1 : e = ((k - 1 : ℤ) : 𝕜) := by rw [he, hk]; push_cast; ring
  have h1 := (A.mul_int u n k hu).2
  have h2 : n * (k : 𝕜) = 1 := by rw [← hk, mul_inv_cancel₀ hn]
  rw [h2, K.pow_one] at h1
  rw [e1]
  refine ⟨K.int_defined _ _ h0, ?_⟩
  rw [K.pow_int, zpow_sub_one₀ h0, ← h1]

/-- A power with an integer exponent is defined at a nonzero base. -/
theorem PowerCalc.defined_toInt {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u p : 𝕜} (hu : u ≠ 0)
    (hk : ∃ k, I.toInt? p = some k) : P.powDefined u p := by
  obtain ⟨k, hk⟩ := hk
  rw [(I.toInt?_eq _ _).1 hk]
  exact K.int_defined u k hu

theorem FunCalc.exp_sinh {I : Interp 𝕜} (A : FunCalc I) (u v : 𝕜) (h : u = v) :
    I.exp u = I.fn .cosh v + I.fn .sinh v := by
  rw [h, A.sinh_exp, A.cosh_exp, ← add_mul]
  linear_combination (-I.exp v) * A.half

theorem FunCalc.exp_neg_sinh {I : Interp 𝕜} (A : FunCalc I) (u v : 𝕜) (h : u = -v) :
    I.exp u = I.fn .cosh v - I.fn .sinh v := by
  rw [h, A.exp_neg, A.sinh_exp, A.cosh_exp, ← sub_mul]
  linear_combination (-(I.exp v)⁻¹) * A.half

theorem FunCalc.double {I : Interp 𝕜} (A : FunCalc I) (u v : 𝕜) (h : u = 2 * v) :
    I.cos u = 1 - 2 * I.sin v ^ 2 ∧ I.sin u = 2 * I.sin v * I.cos v := by
  rw [h]
  exact ⟨A.cos_two v, A.sin_two v⟩

theorem FunCalc.hdouble {I : Interp 𝕜} (A : FunCalc I) (u v : 𝕜) (h : u = 2 * v) :
    I.fn .cosh u = 1 + 2 * I.fn .sinh v ^ 2 ∧ I.fn .sinh u = 2 * I.fn .sinh v * I.fn .cosh v := by
  have e : I.exp (2 * v) = I.exp v ^ 2 := by rw [two_mul, A.exp_add, ← pow_two]
  have h0 := A.exp_ne v
  have h2 := A.half
  rw [h, A.sinh_exp, A.cosh_exp, A.sinh_exp, A.cosh_exp, e]
  generalize I.exp v = x at *
  constructor
  · field_simp
    linear_combination x ^ 2 * h2
  · field_simp
    ring_nf

theorem FunCalc.add {I : Interp 𝕜} (A : FunCalc I) (u v w : 𝕜) (h : u = v + w) :
    I.sin u = I.sin v * I.cos w + I.cos v * I.sin w ∧
    I.cos u = I.cos v * I.cos w - I.sin v * I.sin w := by
  rw [h]
  exact ⟨A.sin_add v w, A.cos_add v w⟩

theorem FunCalc.hadd {I : Interp 𝕜} (A : FunCalc I) (u v w : 𝕜) (h : u = v + w) :
    I.fn .sinh u = I.fn .sinh v * I.fn .cosh w + I.fn .cosh v * I.fn .sinh w ∧
    I.fn .cosh u = I.fn .cosh v * I.fn .cosh w + I.fn .sinh v * I.fn .sinh w := by
  have h2 := A.half
  rw [h]
  simp only [A.sinh_exp, A.cosh_exp, A.exp_add, mul_inv]
  generalize I.exp v = x at *
  generalize I.exp w = y at *
  constructor
  · linear_combination (-(x * y - x⁻¹ * y⁻¹) * 2⁻¹) * h2
  · linear_combination (-(x * y + x⁻¹ * y⁻¹) * 2⁻¹) * h2

/-- The order facts the rules use. -/
structure OrdCalc (I : Interp 𝕜) : Prop where
  ne : ∀ a b, I.lt a b → a ≠ b
  trans : ∀ a b c, I.lt a b → I.lt b c → I.lt a c

/-- The chain rule for a function applied to an expression. -/
theorem chain {F f : 𝕜 → 𝕜} {F' f' t : 𝕜} (h : HasDerivAt F F' (f t))
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun v => F (f v)) (F' * f') t := h.comp t hf

theorem FunCalc.real : FunCalc Interp.real where
  sin := Real.hasDerivAt_sin
  cos := Real.hasDerivAt_cos
  sq := Real.sin_sq_add_cos_sq
  cos_two u := by
    change Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  sin_two := Real.sin_two_mul
  sin_add := Real.sin_add
  cos_add := Real.cos_add
  tan_eq u := by simp [Interp.real, Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  cot_eq u := by simp [Interp.real, Real.cot_eq_cos_div_sin, div_eq_mul_inv]
  sec_eq u := by simp [Interp.real, Fn.sec]
  csc_eq u := by simp [Interp.real, Fn.csc]
  tan_ne _ h := h
  sec_ne _ h := h
  cot_ne _ h := h
  csc_ne _ h := h
  tan_of _ h := h
  sec_of _ h := h
  cot_of _ h := h
  csc_of _ h := h
  exp := Real.hasDerivAt_exp
  exp_ne := Real.exp_ne_zero
  exp_add := Real.exp_add
  sinh := Real.hasDerivAt_sinh
  cosh := Real.hasDerivAt_cosh
  hsq u := by simpa [Interp.real, add_comm] using Real.cosh_sq u
  sinh_def _ := trivial
  cosh_def _ := trivial
  sinh_exp u := by
    change Real.sinh u = (Real.exp u - (Real.exp u)⁻¹) * 2⁻¹
    rw [← Real.exp_neg, Real.sinh_eq, div_eq_mul_inv]
  cosh_exp u := by
    change Real.cosh u = (Real.exp u + (Real.exp u)⁻¹) * 2⁻¹
    rw [← Real.exp_neg, Real.cosh_eq, div_eq_mul_inv]
  exp_neg := Real.exp_neg
  half := by norm_num
  tanh_eq u := by simp [Interp.real, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  coth_eq u := by simp [Interp.real, Fn.coth, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  sech_eq u := by simp [Interp.real, Fn.sech]
  csch_eq u := by simp [Interp.real, Fn.csch]
  tanh_ne u _ := (Real.cosh_pos u).ne'
  sech_ne u _ := (Real.cosh_pos u).ne'
  coth_ne _ h := h
  csch_ne _ h := h
  tanh_of _ _ := trivial
  sech_of _ _ := trivial
  coth_of _ h := h
  csch_of _ h := h

theorem FunCalc.complex : FunCalc Interp.complex where
  sin := Complex.hasDerivAt_sin
  cos := Complex.hasDerivAt_cos
  sq := Complex.sin_sq_add_cos_sq
  cos_two u := by
    change Complex.cos (2 * u) = 1 - 2 * Complex.sin u ^ 2
    rw [Complex.cos_two_mul, Complex.cos_sq']
    ring
  sin_two := Complex.sin_two_mul
  sin_add := Complex.sin_add
  cos_add := Complex.cos_add
  tan_eq u := by simp [Interp.complex, Complex.tan_eq_sin_div_cos, div_eq_mul_inv]
  cot_eq u := by simp [Interp.complex, Complex.cot_eq_cos_div_sin, div_eq_mul_inv]
  sec_eq u := by simp [Interp.complex, FnC.sec]
  csc_eq u := by simp [Interp.complex, FnC.csc]
  tan_ne _ h := h
  sec_ne _ h := h
  cot_ne _ h := h
  csc_ne _ h := h
  tan_of _ h := h
  sec_of _ h := h
  cot_of _ h := h
  csc_of _ h := h
  exp := Complex.hasDerivAt_exp
  exp_ne := Complex.exp_ne_zero
  exp_add := Complex.exp_add
  sinh := Complex.hasDerivAt_sinh
  cosh := Complex.hasDerivAt_cosh
  hsq u := by simpa [Interp.complex, add_comm] using Complex.cosh_sq u
  sinh_def _ := trivial
  cosh_def _ := trivial
  sinh_exp u := by
    change Complex.sinh u = (Complex.exp u - (Complex.exp u)⁻¹) * 2⁻¹
    rw [← Complex.exp_neg, Complex.sinh, div_eq_mul_inv]
  cosh_exp u := by
    change Complex.cosh u = (Complex.exp u + (Complex.exp u)⁻¹) * 2⁻¹
    rw [← Complex.exp_neg, Complex.cosh, div_eq_mul_inv]
  exp_neg := Complex.exp_neg
  half := by norm_num
  tanh_eq u := by simp [Interp.complex, Complex.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  coth_eq u := by simp [Interp.complex, FnC.coth, div_eq_mul_inv]
  sech_eq u := by simp [Interp.complex, FnC.sech]
  csch_eq u := by simp [Interp.complex, FnC.csch]
  tanh_ne _ h := h
  sech_ne _ h := h
  coth_ne _ h := h
  csch_ne _ h := h
  tanh_of _ h := h
  sech_of _ h := h
  coth_of _ h := h
  csch_of _ h := h

theorem LogCalc.real : LogCalc Interp.real where
  ln _ h := Real.hasDerivAt_log (ne_of_gt h)
  ln_ne _ h := ne_of_gt h
  nhds _ h := eventually_gt_nhds h

theorem PowerAlg.real : PowerAlg Interp.real PowerExt.real where
  add u p q hp hq := by
    rcases hp with hp | ⟨hu, i, rfl⟩
    · exact ⟨Or.inl hp, Real.rpow_add hp p q⟩
    · rcases hq with hq | ⟨-, j, rfl⟩
      · exact ⟨Or.inl hq, Real.rpow_add hq _ q⟩
      · exact ⟨Or.inr ⟨hu, i + j, by push_cast; ring⟩,
          Real.rpow_add_intCast hu _ j |>.trans (by
          rw [← Real.rpow_intCast u j]; rfl)⟩
  mul_int u p k hp := by
    rcases hp with hp | ⟨hu, i, rfl⟩
    · exact ⟨Or.inl hp, Real.rpow_mul_intCast hp.le p k⟩
    · refine ⟨Or.inr ⟨hu, i * k, by push_cast; ring⟩, ?_⟩
      change u ^ ((i : ℝ) * (k : ℝ)) = (u ^ (i : ℝ)) ^ k
      rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]
  ne_zero u p hp := by
    rcases hp with hp | ⟨hu, i, rfl⟩
    · exact (Real.rpow_pos_of_pos hp p).ne'
    · change u ^ (i : ℝ) ≠ 0
      rw [Real.rpow_intCast]
      exact zpow_ne_zero i hu
  mul_base e u p hep h hu := by
    have int : ∀ k : ℤ, p = k → PowerExt.real.powDefined e p ∧
        PowerExt.real.pow (e * u) p = PowerExt.real.pow e p * PowerExt.real.pow u p := by
      rintro k rfl
      have heu : e * u ≠ 0 := h.elim ne_of_gt (fun h => h.1)
      refine ⟨Or.inr ⟨left_ne_zero_of_mul heu, k, rfl⟩, ?_⟩
      change (e * u) ^ (k : ℝ) = e ^ (k : ℝ) * u ^ (k : ℝ)
      simp only [Real.rpow_intCast, mul_zpow]
    rcases hep with ⟨k, hk⟩ | he
    · exact int k hk
    · rcases hu with hu | ⟨-, k, hk⟩
      · exact ⟨Or.inl he, Real.mul_rpow (le_of_lt he) hu.le⟩
      · exact int k hk
  const_base F p hF := by
    have h := (Real.hasStrictDerivAt_const_rpow (show 0 < F from hF) p).hasDerivAt
    exact h

theorem PowerAlg.complex : PowerAlg Interp.complex PowerExt.complex where
  add u p q hp hq := by
    have hu : u ≠ 0 := hp.elim Complex.slitPlane_ne_zero (fun h => h.1)
    refine ⟨?_, Complex.cpow_add p q hu⟩
    rcases hp with hp | ⟨-, i, rfl⟩
    · exact Or.inl hp
    · rcases hq with hq | ⟨-, j, rfl⟩
      · exact Or.inl hq
      · exact Or.inr ⟨hu, i + j, by push_cast; ring⟩
  mul_int u p k hp := by
    refine ⟨?_, Complex.cpow_mul_int u p k⟩
    rcases hp with hp | ⟨hu, i, rfl⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hu, i * k, by push_cast; ring⟩
  ne_zero u p hp := by
    have hu : u ≠ 0 := hp.elim Complex.slitPlane_ne_zero (fun h => h.1)
    exact fun h => hu ((Complex.cpow_eq_zero_iff u p).1 h).1
  mul_base e u p hep h hu := by
    have int : ∀ k : ℤ, p = k → PowerExt.complex.powDefined e p ∧
        PowerExt.complex.pow (e * u) p = PowerExt.complex.pow e p * PowerExt.complex.pow u p := by
      rintro k rfl
      have heu : e * u ≠ 0 := h.elim Complex.slitPlane_ne_zero (fun h => h.1)
      refine ⟨Or.inr ⟨left_ne_zero_of_mul heu, k, rfl⟩, ?_⟩
      change (e * u) ^ (k : ℂ) = e ^ (k : ℂ) * u ^ (k : ℂ)
      simp only [Complex.cpow_intCast, mul_zpow]
    rcases hep with ⟨k, hk⟩ | he
    · exact int k hk
    · have hu0 : u ≠ 0 := hu.elim Complex.slitPlane_ne_zero (fun h => h.1)
      obtain ⟨h1, h2⟩ : 0 < e.re ∧ e.im = 0 := by
        have he' : (0 : ℂ).im = 0 ∧ e.im = 0 ∧ (0 : ℂ).re < e.re := he
        have := he'
        exact ⟨by simpa using this.2.2, this.2.1⟩
      have hr : e = (e.re : ℂ) := Complex.ext rfl (by simpa using h2)
      refine ⟨Or.inl (Or.inl h1), ?_⟩
      change (e * u) ^ p = e ^ p * u ^ p
      rw [hr, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast h1.ne') hu0),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast h1.ne'), Complex.cpow_def_of_ne_zero hu0,
        Complex.log_ofReal_mul h1 hu0, Complex.ofReal_log h1.le, ← Complex.exp_add, add_mul]
  const_base F p hF := by
    have h := (Complex.hasStrictDerivAt_const_cpow (x := F) (y := p) (Or.inl hF)).hasDerivAt
    exact h

theorem OrdCalc.real : OrdCalc Interp.real where
  ne _ _ h := ne_of_lt h
  trans _ _ _ h1 h2 := lt_trans h1 h2

theorem OrdCalc.complex : OrdCalc Interp.complex where
  ne a b h e := by
    obtain ⟨-, -, h⟩ : a.im = 0 ∧ b.im = 0 ∧ a.re < b.re := h
    exact absurd h (by rw [e]; exact lt_irrefl _)
  trans a b c h1 h2 := by
    obtain ⟨ha, -, h1⟩ : a.im = 0 ∧ b.im = 0 ∧ a.re < b.re := h1
    obtain ⟨-, hc, h2⟩ : b.im = 0 ∧ c.im = 0 ∧ b.re < c.re := h2
    exact ⟨ha, hc, lt_trans h1 h2⟩

end OSR.FractionalPower
