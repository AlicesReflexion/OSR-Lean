module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp47Algebra
public import OSR.Handoff.Lp48Algebra
public import OSR.Handoff.Lp49Algebra

@[expose] public section

/-! # RUBI 4.17.3.0 §1.4.1: simplification of algebraic functions

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only, and
counterexamples to #57. -/

namespace OSR.Rubi.Section1_4_1

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] Lp47Algebra.r141c56 Lp48Algebra.r141c52 Lp48Algebra.r141c53
  Lp49Algebra.r141c2 Lp49Algebra.r141c16 Lp49Algebra.r141c34

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- If `a z (2 c - z) / c^2` has a power, so have the factors `z` and `a (2 c - z) / c^2`. -/
private theorem real_factors (a c z p : ℝ) (ha : Interp.real.lt 0 a) (hc : Interp.real.lt 0 c)
    (h : PowerExt.real.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.real.lt 0 (a * c⁻¹) ∧ PowerExt.real.powDefined z p ∧
      PowerExt.real.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  simp only [Interp.real] at ha hc ⊢
  refine ⟨by positivity, ?_⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  rcases h with h | ⟨h0, k, hk⟩
  · have hz : 0 < z := by
      by_contra hz
      push Not at hz
      have : 0 ≤ a * (c ^ 2)⁻¹ * (2 * c - z) := mul_nonneg hr.le (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    exact ⟨Or.inl hz, Or.inl (pos_of_mul_pos_right h hz.le)⟩
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

private theorem complex_factors (a c z p : ℂ) (ha : Interp.complex.lt 0 a)
    (hc : Interp.complex.lt 0 c)
    (h : PowerExt.complex.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.complex.lt 0 (a * c⁻¹) ∧ PowerExt.complex.powDefined z p ∧
      PowerExt.complex.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨c, hc', rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = r := ⟨c.re, hc.2.2, Complex.ext rfl hc.2.1⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  have e1 : (a : ℂ) * ((c : ℂ) ^ 2)⁻¹ = ((a * (c ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (a : ℂ) * (c : ℂ)⁻¹ = ((a * c⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e1] at h ⊢
  rw [e2]
  generalize a * (c ^ 2)⁻¹ = r at *
  refine ⟨⟨rfl, rfl, Complex.zero_re ▸ mul_pos ha' (inv_pos.2 hc')⟩, ?_⟩
  rcases h with h | ⟨h0, k, hk⟩
  · have hw {w z : ℂ} (hs : z + w = 2 * c) (h : z * (r * w) ∈ Complex.slitPlane) :
        z ∈ Complex.slitPlane := by
      by_contra hz
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
      have h1 := congrArg Complex.re hs
      have h2 := congrArg Complex.im hs
      simp [hz.2] at h1 h2
      rw [Complex.mem_slitPlane_iff] at h
      simp [hz.2, h2] at h
      have : 0 ≤ r * w.re := mul_nonneg hr.le (by linarith [hz.1])
      nlinarith [mul_nonneg (neg_nonneg.2 hz.1) this]
    have h1 := hw (w := 2 * c - z) (z := z) (by ring) h
    have h2 := hw (w := z) (z := 2 * c - z) (by ring) (by convert h using 1; ring)
    refine ⟨Or.inl h1, Or.inl ?_⟩
    rw [Complex.mem_slitPlane_iff] at h2 ⊢
    simpa [hr, hr.ne'] using h2
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

/-- The positive constants of #18. -/
private theorem real_signs (a d s : ℝ) (ha : Interp.real.lt 0 a) (hd : Interp.real.lt d 0)
    (hs : Interp.real.lt 0 s) : Interp.real.lt 0 (a ^ 2) ∧ Interp.real.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0 := by
  simp only [Interp.real] at *
  exact ⟨by positivity, neg_pos.2 (mul_neg_of_neg_of_pos hd (inv_pos.2 hs)), ha.ne', hd.ne, hs.ne'⟩

private theorem complex_signs (a d s : ℂ) (ha : Interp.complex.lt 0 a)
    (hd : Interp.complex.lt d 0) (hs : Interp.complex.lt 0 s) :
    Interp.complex.lt 0 (a ^ 2) ∧ Interp.complex.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0 := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨d, hd', rfl⟩ : ∃ r : ℝ, r < 0 ∧ d = r := ⟨d.re, hd.2.2, Complex.ext rfl hd.1⟩
  obtain ⟨s, hs', rfl⟩ : ∃ r : ℝ, 0 < r ∧ s = r := ⟨s.re, hs.2.2, Complex.ext rfl hs.2.1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := real_signs a d s ha' hd' hs'
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  exact ⟨⟨rfl, Complex.ofReal_im _, h1⟩, ⟨rfl, Complex.ofReal_im _, h2⟩,
    by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h5⟩

/-- A positive constant factor comes out of a power. -/
private theorem real_posMul (r z p : ℝ) (hr : Interp.real.lt 0 r)
    (h : PowerExt.real.powDefined (r * z) p) : PowerExt.real.powDefined z p ∧
      PowerExt.real.pow (r * z) p = PowerExt.real.pow r p * PowerExt.real.pow z p ∧
      PowerExt.real.powDefined r⁻¹ (-p) ∧ PowerExt.real.pow r⁻¹ (-p) = PowerExt.real.pow r p := by
  simp only [Interp.real] at hr
  refine ⟨?_, ?_, Or.inl (inv_pos.2 hr), ?_⟩
  · rcases h with h | ⟨h0, k, hk⟩
    · exact Or.inl (pos_of_mul_pos_right h hr.le)
    · exact Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩
  · rcases h with h | ⟨h0, k, rfl⟩
    · exact Real.mul_rpow hr.le (pos_of_mul_pos_right h hr.le).le
    · simp only [PowerCalc.real.pow_int, mul_zpow]
  · change r⁻¹ ^ (-p) = r ^ p
    rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]

private theorem complex_posMul (r z p : ℂ) (hr : Interp.complex.lt 0 r)
    (h : PowerExt.complex.powDefined (r * z) p) : PowerExt.complex.powDefined z p ∧
      PowerExt.complex.pow (r * z) p = PowerExt.complex.pow r p * PowerExt.complex.pow z p ∧
      PowerExt.complex.powDefined r⁻¹ (-p) ∧
      PowerExt.complex.pow r⁻¹ (-p) = PowerExt.complex.pow r p := by
  obtain ⟨r, hr', rfl⟩ : ∃ s : ℝ, 0 < s ∧ r = s := ⟨r.re, hr.2.2, Complex.ext rfl hr.2.1⟩
  have hz := right_ne_zero_of_mul (PowerCalc.complex.ne_zero _ _ h)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have hs : (r : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hr')
  refine ⟨?_, ?_, Or.inl (by rw [← Complex.ofReal_inv]; exact Or.inl (by simpa using hr')), ?_⟩
  · rcases h with h | ⟨-, k, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr', hr'.ne'] using h
    · exact Or.inr ⟨hz, k, hk⟩
  · change ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr' hz, ← Complex.exp_add,
      Complex.ofReal_log hr'.le]
    ring_nf
  · change ((r : ℂ)⁻¹) ^ (-p) = (r : ℂ) ^ p
    rw [Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hs).1, Complex.cpow_neg, inv_inv]

private theorem real_product (e1 e2 f1 f2 y r : ℝ)
    (h1 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e1)
    (h2 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e2) (_ : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.real.powDefined (e1 + f1 * y) r) (d2 : PowerExt.real.powDefined (e2 + f2 * y) r)
      :
    PowerExt.real.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.real.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.real.pow (e1 + f1 * y) r * PowerExt.real.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.real.ne_zero _ _ d1
  have n2 := PowerCalc.real.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.real.pow_int, mul_zpow, and_true]
    exact PowerCalc.real.int_defined _ k (mul_ne_zero n1 n2)
  · have p1 := d1.resolve_right fun h => hr h.2
    have p2 := d2.resolve_right fun h => hr h.2
    exact ⟨Or.inl (mul_pos p1 p2), Real.mul_rpow p1.le p2.le⟩

private theorem complex_product (e1 e2 f1 f2 y r : ℂ)
    (h1 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e1)
    (h2 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e2)
    (h : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.complex.powDefined (e1 + f1 * y) r)
    (d2 : PowerExt.complex.powDefined (e2 + f2 * y) r) :
    PowerExt.complex.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.complex.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.complex.pow (e1 + f1 * y) r * PowerExt.complex.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.complex.ne_zero _ _ d1
  have n2 := PowerCalc.complex.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.complex.pow_int, mul_zpow, and_true]
    exact PowerCalc.complex.int_defined _ k (mul_ne_zero n1 n2)
  have nr : ¬∃ k, Interp.complex.toInt? r = some k := fun ⟨k, hk⟩ =>
    hr ⟨k, (Interp.complex.toInt?_eq _ _).1 hk⟩
  have p1 := d1.resolve_right fun h => hr h.2
  have p2 := d2.resolve_right fun h => hr h.2
  obtain ⟨-, i1, q1⟩ := h1.resolve_left nr
  obtain ⟨-, i2, q2⟩ := h2.resolve_left nr
  simp only [Complex.zero_re] at q1 q2
  generalize hz : e1 + f1 * y = z at *
  generalize hw : e2 + f2 * y = w at *
  -- A positive combination of the two factors is a positive real, so their arguments have
  -- opposite signs and add up without wrapping around.
  have hs : e2 * z + e1 * w = 2 * e1 * e2 := by rw [← hz, ← hw]; linear_combination y * h
  have him : e2.re * z.im + e1.re * w.im = 0 := by
    simpa [i1, i2] using congrArg Complex.im hs
  have a1 := Complex.mem_slitPlane_iff_arg.1 p1
  have a2 := Complex.mem_slitPlane_iff_arg.1 p2
  have hsum : z.arg + w.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
    have b1 := Complex.neg_pi_lt_arg z
    have b2 := Complex.neg_pi_lt_arg w
    have c1 := lt_of_le_of_ne (Complex.arg_le_pi z) a1.1
    have c2 := lt_of_le_of_ne (Complex.arg_le_pi w) a2.1
    rcases le_or_gt 0 z.im with hzi | hzi
    · have hwi : w.im ≤ 0 := by nlinarith [mul_nonneg q2.le hzi]
      have := Complex.arg_nonneg_iff.2 hzi
      rcases hwi.lt_or_eq with hwi | hwi
      · have := Complex.arg_neg_iff.2 hwi
        constructor <;> linarith
      · have hw0 : w.arg = 0 := by
          rw [Complex.arg_eq_zero_iff]
          exact ⟨((Complex.mem_slitPlane_iff.1 p2).resolve_right (by simp [hwi])).le, hwi⟩
        constructor <;> linarith
    · have hwi : 0 ≤ w.im := by nlinarith [mul_neg_of_pos_of_neg q2 hzi]
      have := Complex.arg_neg_iff.2 hzi
      have := Complex.arg_nonneg_iff.2 hwi
      constructor <;> linarith
  have hmem : z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hsum.1, hsum.2.le⟩
  refine ⟨Or.inl (Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero n1 n2⟩), ?_⟩
  · rw [Complex.arg_mul n1 n2 hmem]
    exact hsum.2.ne
  · simp only [PowerExt.complex]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero n1 n2), Complex.cpow_def_of_ne_zero n1,
      Complex.cpow_def_of_ne_zero n2, Complex.log_mul n1 n2 hmem, ← Complex.exp_add]
    ring_nf

private theorem real_combine (u m n : ℝ) (k : ℤ) (hm : PowerExt.real.powDefined u m)
    (hn : PowerExt.real.powDefined u n) : PowerExt.real.powDefined u (m + n * k) ∧
    PowerExt.real.pow u (m + n * k) = PowerExt.real.pow u m * PowerExt.real.pow u n ^ k := by
  by_cases hu : 0 < u
  · exact ⟨Or.inl hu, (Real.rpow_add hu _ _).trans (by rw [Real.rpow_mul_intCast hu.le]; rfl)⟩
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  refine ⟨Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩, ?_⟩
  rw [← Int.cast_mul, ← Int.cast_add]
  simp only [PowerCalc.real.pow_int]
  rw [zpow_add₀ h0, zpow_mul]

private theorem complex_combine (u m n : ℂ) (k : ℤ) (hm : PowerExt.complex.powDefined u m)
    (hn : PowerExt.complex.powDefined u n) : PowerExt.complex.powDefined u (m + n * k) ∧
    PowerExt.complex.pow u (m + n * k) =
      PowerExt.complex.pow u m * PowerExt.complex.pow u n ^ k := by
  refine ⟨?_, (Complex.cpow_add _ _ (PowerCalc.complex.ne_zero _ _ hm)).trans
    (by rw [mul_comm n, Complex.cpow_int_mul]; rfl)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The square of `x^n`. -/
private theorem double {I : Interp 𝕜} {P : PowerExt I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) :
    P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n ^ 2 := by
  have := combine x n n 1 h h
  rwa [zpow_one, ← sq, show n + n * ((1 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at this

omit [CharZero 𝕜] in
/-- #2: `a + b x + c x^2 = (d + e x) (a / d + c x / e)` when `c d^2 - b d e + a e^2 = 0`. -/
private theorem r141c2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp49Algebra.r141c2Nondeg.conditions Lp49Algebra.r141c2Nondeg.body
      Lp49Algebra.r141c2Nondeg.result Lp49Algebra.r141c2Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp49Algebra.r141c2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "u" = u at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hL, hA⟩ := hF
  have hs (x : 𝕜) : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hrel
  simp only [hs] at *
  refine ⟨⟨hL.mono fun x h => K.defined_of_eq k h (add_comm _ _), ⟨Or.inl hd, Or.inl he⟩,
    hA.mono fun x h => K.int_defined _ _ (right_ne_zero_of_mul (K.ne_zero _ _ h))⟩,
    fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [K.pow_eq k (K.ne_zero _ _ hL.self_of_nhds) (add_comm _ _), K.pow_int, K.pow_int, mul_zpow]
  ring

theorem r141c2Nondeg_holdsF_real : Lp49Algebra.r141c2Nondeg.HoldsF .real :=
  r141c2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r141c2Nondeg_holdsF_complex : Lp49Algebra.r141c2Nondeg.HoldsF .complex :=
  r141c2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #16: `A + B v + C v^2` has the factor `a + b v` when `A b^2 - a b B + a^2 C = 0`. -/
private theorem r141c16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp49Algebra.r141c16Nondeg.conditions Lp49Algebra.r141c16Nondeg.body
      Lp49Algebra.r141c16Nondeg.result Lp49Algebra.r141c16Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp49Algebra.r141c16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "u" = u, env "v" = v, env "A" = A, env
    "B" = B, env "C" = C at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, -, hb⟩ := hcs
  have hA0 := K.ne_zero _ _ hF
  refine ⟨K.defined_add_one hF, fun Φ h1 => ⟨Or.inl (pow_ne_zero 2 hb), ?_⟩⟩
  have key : A + B * v + C * v ^ 2 =
      (b ^ 2)⁻¹ * ((a + b * v) * (b * B + -(a * C) + b * C * v)) := by
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 hb)]
    linear_combination hrel
  convert h1.const_mul (b ^ 2)⁻¹ using 1
  rw [K.pow_add_one m hA0, key]
  ring

theorem r141c16Nondeg_holdsF_real : Lp49Algebra.r141c16Nondeg.HoldsF .real :=
  r141c16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r141c16Nondeg_holdsF_complex : Lp49Algebra.r141c16Nondeg.HoldsF .complex :=
  r141c16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #18: `(a + b x^n)^m (c + d x^(2 n))^(-m)` when `b^2 c + a^2 d = 0`, `a > 0` and `d < 0`. -/
private theorem r141c18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r)
    (factors : ∀ a c z p : 𝕜, I.lt 0 a → I.lt 0 c →
      P.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p → I.lt 0 (a * c⁻¹) ∧
        P.powDefined z p ∧ P.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p)
    (posMul : ∀ r z p : 𝕜, I.lt 0 r → P.powDefined (r * z) p → P.powDefined z p ∧
      P.pow (r * z) p = P.pow r p * P.pow z p ∧ P.powDefined r⁻¹ (-p) ∧
        P.pow r⁻¹ (-p) = P.pow r p)
    (signs : ∀ a d s : 𝕜, I.lt 0 a → I.lt d 0 → I.lt 0 s → I.lt 0 (a ^ 2) ∧ I.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0) :
    AntiderivRecHoldsF I P "x" Lp49Algebra.r141c18.conditions Lp49Algebra.r141c18.body
      Lp49Algebra.r141c18.result Lp49Algebra.r141c18.integrals := by
  intro env hcs t hF
  simp [Lp49Algebra.r141c18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "j" = j, env "m" = m, env
    "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, hrel, ha, hd, hb⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  obtain ⟨ha2, hr, ha0, hd0, hb2⟩ := signs a d (b ^ 2) ha hd hb
  have hs (x : 𝕜) (hx : P.powDefined x n) : c + d * P.pow x (2 * n) =
      -(d * (b ^ 2)⁻¹) * ((a + b * P.pow x n) * (a ^ 2 * (a ^ 2)⁻¹ * (2 * a -
        (a + b * P.pow x n)))) := by
    have key : c = -(a ^ 2 * d) * (b ^ 2)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hb2]
      linear_combination hrel
    have h1 := mul_inv_cancel₀ hb2
    rw [(double combine hx).2, mul_inv_cancel₀ (pow_ne_zero 2 ha0), key]
    linear_combination -d * P.pow x n ^ 2 * h1
  have he (y : 𝕜) : a ^ 2 * (a ^ 2)⁻¹ * (2 * a - (a + b * y)) = a + -b * y := by
    rw [mul_inv_cancel₀ (pow_ne_zero 2 ha0)]
    ring
  have hm (x : 𝕜) (hx : P.powDefined x n) (hc : P.powDefined (c + d * P.pow x (2 * n)) (-m)) :
      P.powDefined (a + -b * P.pow x n) (-m) ∧ P.pow (c + d * P.pow x (2 * n)) (-m) =
        P.pow (-(d * (b ^ 2)⁻¹)) (-m) *
          (P.pow (a + b * P.pow x n) (-m) * P.pow (a + -b * P.pow x n) (-m)) := by
    rw [hs x hx] at hc ⊢
    obtain ⟨h1, h2, -⟩ := posMul _ _ _ hr hc
    obtain ⟨-, h3, h4⟩ := factors _ _ _ _ ha2 ha h1
    rw [he] at h4
    rw [h2, he, (product a a b (-b) _ (-m) (Or.inr ha) (Or.inr ha) (by ring) h3 h4).2]
    exact ⟨h4, rfl⟩
  have hB (y : 𝕜) : a + -(b * y) = a + -b * y := by ring
  simp only [hB]
  have hN0 := hN.self_of_nhds
  have hA0 := hA.self_of_nhds
  have hC0 := hC.self_of_nhds
  have hz := K.ne_zero _ _ hA0
  have hr1 : -(b ^ 2 * d⁻¹) = (-(d * (b ^ 2)⁻¹))⁻¹ := by
    rw [inv_neg, mul_inv, inv_inv]
    ring
  obtain ⟨-, -, h5, h6⟩ := posMul _ _ _ hr (hs t hN0 ▸ hC0)
  rw [neg_neg] at h5 h6
  have hc1 := (combine (a + b * P.pow t n) ((0 : ℤ) : 𝕜) m (-1) (K.int_defined _ 0 hz) hA0).2
  rw [K.pow_int, zpow_zero, one_mul, zpow_neg_one, Int.cast_zero, zero_add, Int.cast_neg,
    Int.cast_one, mul_neg_one] at hc1
  refine ⟨⟨hN, (hN.and hC).mono fun x h => (hm x h.1 h.2).1⟩, fun Φ h1 =>
    ⟨⟨Or.inl hd0, hr1 ▸ h5⟩, ?_⟩⟩
  convert h1.const_mul (P.pow (-(b ^ 2 * d⁻¹)) m) using 1
  rw [(hm t hN0 hC0).2, hr1, h6, hc1]
  have hU : P.pow (a + b * P.pow t n) m ≠ 0 := by
    intro h0
    have h1 := (combine (a + b * P.pow t n) m m (-1) hA0 hA0).2
    rw [show m + m * ((-1 : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) by push_cast; ring, K.pow_int, h0] at h1
    simp at h1
  field_simp

theorem r141c18_holdsF_real : Lp49Algebra.r141c18.HoldsF .real :=
  r141c18_holdsF Interp.real PowerExt.real PowerCalc.real
    real_combine real_product real_factors real_posMul real_signs

theorem r141c18_holdsF_complex : Lp49Algebra.r141c18.HoldsF .complex :=
  r141c18_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_combine complex_product complex_factors complex_posMul complex_signs

omit [CharZero 𝕜] in
/-- #34: an integer power of `v` joins a power of `b v`. -/
private theorem r141c34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp49Algebra.r141c34Nondeg.conditions Lp49Algebra.r141c34Nondeg.body
      Lp49Algebra.r141c34Nondeg.result Lp49Algebra.r141c34Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp49Algebra.r141c34Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "n" = n, env "v" = v, env "Fx" = Fx at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨-, hB⟩ := hF
  have hB0 := K.ne_zero _ _ hB
  have hb := left_ne_zero_of_mul hB0
  simp only [K.pow_int]
  refine ⟨K.defined_of_eq k hB (add_comm _ _), fun Φ h1 =>
    ⟨⟨K.int_defined b k hb, Or.inl (zpow_ne_zero k hb)⟩, ?_⟩⟩
  convert h1.const_mul (b ^ k)⁻¹ using 1
  rw [K.pow_eq k hB0 (add_comm _ _), mul_zpow]
  field_simp [zpow_ne_zero k hb]

theorem r141c34Nondeg_holdsF_real : Lp49Algebra.r141c34Nondeg.HoldsF .real :=
  r141c34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r141c34Nondeg_holdsF_complex : Lp49Algebra.r141c34Nondeg.HoldsF .complex :=
  r141c34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #42: `(a1 + b1 x^(n/2))^p (a2 + b2 x^(n/2))^p = (a1 a2 + b1 b2 x^n)^p` when `a2 b1 + a1 b2 =
  0`. -/
private theorem r141c42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" Lp48Algebra.r141c42.conditions Lp48Algebra.r141c42.body
      Lp48Algebra.r141c42.result Lp48Algebra.r141c42.integrals := by
  intro env hcs t hF
  simp [Lp48Algebra.r141c42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" = q, env "u" = u, env
    "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨hH, hA⟩, -, hB⟩, hN, hC⟩ := hF
  have h2n : 2 * non2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x non2) : a1 * a2 + b1 * b2 * P.pow x n =
      (a1 + b1 * P.pow x non2) * (a2 + b2 * P.pow x non2) := by
    rw [← h2n, (double combine hx).2]
    linear_combination -P.pow x non2 * hrel
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x non2) p h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (a1 * a2 + b1 * b2 * P.pow x n) p :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem r141c42_holdsF_real : Lp48Algebra.r141c42.HoldsF .real :=
  r141c42_holdsF Interp.real PowerExt.real PowerCalc.real real_combine real_product

theorem r141c42_holdsF_complex : Lp48Algebra.r141c42.HoldsF .complex :=
  r141c42_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine complex_product

/-- #43: #42 next to a power of a trinomial. -/
private theorem r141c43_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" Lp48Algebra.r141c43.conditions Lp48Algebra.r141c43.body
      Lp48Algebra.r141c43.result Lp48Algebra.r141c43.integrals := by
  intro env hcs t hF
  simp [Lp48Algebra.r141c43, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env "q" = q, env
    "u" = u, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "non2" = non2, env
    "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, rfl, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨hH, hA⟩, -, hB⟩, ⟨hN, hN2⟩, hC⟩ := hF
  have h2n : 2 * non2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x non2) : a1 * a2 + b1 * b2 * P.pow x n =
      (a1 + b1 * P.pow x non2) * (a2 + b2 * P.pow x non2) := by
    rw [← h2n, (double combine hx).2]
    linear_combination -P.pow x non2 * hrel
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x non2) p h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (a1 * a2 + b1 * b2 * P.pow x n) p :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem r141c43_holdsF_real : Lp48Algebra.r141c43.HoldsF .real :=
  r141c43_holdsF Interp.real PowerExt.real PowerCalc.real real_combine real_product

theorem r141c43_holdsF_complex : Lp48Algebra.r141c43.HoldsF .complex :=
  r141c43_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine complex_product

/-- #46: #42 next to two powers of binomials. -/
private theorem r141c46_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" Lp48Algebra.r141c46.conditions Lp48Algebra.r141c46.body
      Lp48Algebra.r141c46.result Lp48Algebra.r141c46.integrals := by
  intro env hcs t hF
  simp [Lp48Algebra.r141c46, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r, env "e1" = e1, env "f1" = f1, env "e2" = e2, env "f2" = f2, env "n2" = n2
    at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨⟨hN, hP⟩, -, hC⟩, hH, hA⟩, -, hB⟩ := hF
  have h2n : 2 * n2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x n2) : e1 * e2 + f1 * f2 * P.pow x n =
      (e1 + f1 * P.pow x n2) * (e2 + f2 * P.pow x n2) := by
    rw [← h2n, (double combine hx).2]
    linear_combination -P.pow x n2 * hrel
  have hp (x : 𝕜) := product e1 e2 f1 f2 (P.pow x n2) r h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (e1 * e2 + f1 * f2 * P.pow x n) r :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem r141c46_holdsF_real : Lp48Algebra.r141c46.HoldsF .real :=
  r141c46_holdsF Interp.real PowerExt.real PowerCalc.real real_combine real_product

theorem r141c46_holdsF_complex : Lp48Algebra.r141c46.HoldsF .complex :=
  r141c46_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine complex_product

omit [CharZero 𝕜] in
/-- #52: `c + d x^n = (d / b) (a + b x^n)` when `b c = a d`, inside a power. -/
private theorem r141c52Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp48Algebra.r141c52Nondeg.conditions Lp48Algebra.r141c52Nondeg.body
      Lp48Algebra.r141c52Nondeg.result Lp48Algebra.r141c52Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp48Algebra.r141c52Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, hrel, hb⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have e2 (x : 𝕜) : P.pow x (2 * (k : 𝕜)) = x ^ (2 * k) := by exact_mod_cast K.pow_int x (2 * k)
  simp only [K.pow_int, e2] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have hC1 (y : 𝕜) : c + d * y = d * b⁻¹ * (a + b * y) := by
    field_simp
    linear_combination hrel
  have hd := left_ne_zero_of_mul (hC1 _ ▸ K.ne_zero _ _ hC.self_of_nhds)
  have hs (y : 𝕜) : e * (d * b⁻¹) ^ k * (a + b * y) ^ (2 * k) =
      e * (a + b * y) ^ k * (c + d * y) ^ k := by
    rw [hC1, mul_zpow _ (a + b * y), two_mul, zpow_add' (by
      by_cases h : k = 0
      · simp [h]
      · exact Or.inr (by omega))]
    ring
  have hA2 := hA.mono fun x h => K.int_defined _ (2 * k) (K.ne_zero _ _ h)
  push_cast at hA2
  simp only [hs]
  exact ⟨⟨⟨⟨Or.inl hb, K.int_defined _ k hd⟩, hN, hA2⟩, hE⟩, fun Φ h1 => h1⟩

theorem r141c52Nondeg_holdsF_real : Lp48Algebra.r141c52Nondeg.HoldsF .real :=
  r141c52Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r141c52Nondeg_holdsF_complex : Lp48Algebra.r141c52Nondeg.HoldsF .complex :=
  r141c52Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #53: `(a + b x^n) (c + d x^n) = -a^2 d / b + b d x^(2 n)` when `b c = -a d`, inside a power. -/
private theorem r141c53Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" Lp48Algebra.r141c53Nondeg.conditions Lp48Algebra.r141c53Nondeg.body
      Lp48Algebra.r141c53Nondeg.result Lp48Algebra.r141c53Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp48Algebra.r141c53Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, hrel, hb⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_int] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have hs (x : 𝕜) (hx : P.powDefined x n) : -(a ^ 2 * d * b⁻¹) + b * d * P.pow x (2 * n) =
      (a + b * P.pow x n) * (c + d * P.pow x n) := by
    rw [(double combine hx).2]
    field_simp
    linear_combination (-a - b * P.pow x n) * hrel
  have hD := (hN.and (hA.and hC)).mono fun x h => (hs x h.1).symm ▸ K.int_defined _ k
    (mul_ne_zero (K.ne_zero _ _ h.2.1) (K.ne_zero _ _ h.2.2))
  have hG := (hN.and hE).mono fun x h => show P.powDefined
      (e * (-(a ^ 2 * d * b⁻¹) + b * d * P.pow x (2 * n)) ^ k) p by
    rw [hs x h.1, mul_zpow, ← mul_assoc]
    exact h.2
  refine ⟨⟨⟨⟨Or.inl hb, hN.mono fun x h => (double combine h).1⟩, hD⟩, hG⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [hs t hN.self_of_nhds, mul_zpow, ← mul_assoc e]

theorem r141c53Nondeg_holdsF_real : Lp48Algebra.r141c53Nondeg.HoldsF .real :=
  r141c53Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem r141c53Nondeg_holdsF_complex : Lp48Algebra.r141c53Nondeg.HoldsF .complex :=
  r141c53Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #55: the product of two binomials is expanded inside a power. -/
private theorem r141c55_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" Lp48Algebra.r141c55.conditions Lp48Algebra.r141c55.body
      Lp48Algebra.r141c55.result Lp48Algebra.r141c55.integrals := by
  intro env _ t hF
  simp [Lp48Algebra.r141c55, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "u" = u at *
  obtain ⟨hN, hE⟩ := hF
  have hs (x : 𝕜) (hx : P.powDefined x n) :
      a * c * e + (b * c + a * d) * e * P.pow x n + b * d * e * P.pow x (2 * n) =
        e * (a + b * P.pow x n) * (c + d * P.pow x n) := by
    rw [(double combine hx).2]
    ring
  refine ⟨⟨⟨hN, hN.mono fun x h => (double combine h).1⟩, (hN.and hE).mono fun x h =>
    (hs x h.1).symm ▸ h.2⟩, fun Φ h1 => ?_⟩
  rwa [hs t hN.self_of_nhds] at h1

theorem r141c55_holdsF_real : Lp48Algebra.r141c55.HoldsF .real :=
  r141c55_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem r141c55_holdsF_complex : Lp48Algebra.r141c55.HoldsF .complex :=
  r141c55_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #56: `(a + b x^n) / (c + d x^n) = b / d` when `b c = a d`, inside a power. -/
private theorem r141c56Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp47Algebra.r141c56Nondeg.conditions Lp47Algebra.r141c56Nondeg.body
      Lp47Algebra.r141c56Nondeg.result Lp47Algebra.r141c56Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp47Algebra.r141c56Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "u" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, hd⟩ := hcs
  obtain ⟨⟨-, hC⟩, hE⟩ := hF
  have hC0 := K.ne_of_closed_neg_one hC.self_of_nhds
  have hs : e * (a + b * P.pow t n) * (c + d * P.pow t n)⁻¹ = b * e * d⁻¹ := by
    have key : a + b * P.pow t n = b * d⁻¹ * (c + d * P.pow t n) := by
      field_simp
      linear_combination -hrel
    rw [key]
    field_simp
  have hE := hE.self_of_nhds
  rw [hs] at hE ⊢
  intro Φ h1
  refine ⟨⟨Or.inl hd, hE⟩, ?_⟩
  convert h1.const_mul (P.pow (b * e * d⁻¹) p) using 1
  ring

theorem r141c56Nondeg_holdsF_real : Lp47Algebra.r141c56Nondeg.HoldsF .real :=
  r141c56Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r141c56Nondeg_holdsF_complex : Lp47Algebra.r141c56Nondeg.HoldsF .complex :=
  r141c56Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #66: `a + b / (c + d x^n)` over a common denominator, inside a power. -/
private theorem r141c66_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp47Algebra.r141c66.conditions Lp47Algebra.r141c66.body
      Lp47Algebra.r141c66.result Lp47Algebra.r141c66.integrals := by
  intro env _ t hF
  simp [Lp47Algebra.r141c66, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "u" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hN, hC⟩, hE⟩ := hF
  have hs (x : 𝕜) (hx : c + d * P.pow x n ≠ 0) :
      (b + a * c + a * d * P.pow x n) * (c + d * P.pow x n)⁻¹ =
        a + b * (c + d * P.pow x n)⁻¹ := by
    field_simp
    ring
  have hC1 := hC.mono fun x h => K.ne_of_closed_neg_one h
  refine ⟨⟨⟨hN, hC⟩, (hC1.and hE).mono fun x h => (hs x h.1).symm ▸ h.2⟩, fun Φ h1 => ?_⟩
  rwa [hs t hC1.self_of_nhds] at h1

theorem r141c66_holdsF_real : Lp47Algebra.r141c66.HoldsF .real :=
  r141c66_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r141c66_holdsF_complex : Lp47Algebra.r141c66.HoldsF .complex :=
  r141c66_holdsF Interp.complex PowerExt.complex PowerCalc.complex

private theorem not_int {x : 𝕜} (q d : ℤ) (hx : (d : 𝕜) * x = q) (hd : ¬d ∣ q) :
    ¬∃ k : ℤ, x = k := by
  rintro ⟨k, rfl⟩
  exact hd ⟨k, by exact_mod_cast hx.symm⟩

/-- #57: at `b = c = d = e = n = 1`, `p = 1/2`, `a = u = 0` and `x = -2` the integrand contains
`(x / (1 + x))^(1/2)`, a power of `2`, but the integral contains `x^(1/2)`. -/
theorem r141c57_counterexample_holdsF_real : ¬Lp47Algebra.r141c57.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s = "a" ∨ s = "u" then 0 else 1
  have hcs : ∀ c ∈ Lp47Algebra.r141c57.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp47Algebra.r141c57, CondF, DefinedF, evalF, env, PowerExt.real, Interp.real]
  have hF : ∀ᶠ v in 𝓝 (-2 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      Lp47Algebra.r141c57.body := by
    have hn : ∀ᶠ x in 𝓝 (-2 : ℝ), x ≠ 0 ∧ 1 + x ≠ 0 :=
      (continuousAt_id.eventually_ne (by norm_num)).and
        ((continuousAt_const.add continuousAt_id).eventually_ne (by norm_num))
    simp only [Lp47Algebra.r141c57, DefinedF, evalF, env, PowerExt.real, Interp.real,
      Function.update]
    simp
    refine ⟨⟨hn.mono fun x h => Or.inr ⟨h.1, 1, by simp⟩, hn.mono fun x h =>
      Or.inr (Or.inr ⟨h.2, -1, by simp⟩)⟩, ?_⟩
    filter_upwards [Iio_mem_nhds (show (-2 : ℝ) < -1 by norm_num)] with x hx
    have hx : x < -1 := hx
    have h1 : (1 + x)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
    rw [← Real.rpow_neg_one] at h1
    exact Or.inl (mul_pos_of_neg_of_neg (by linarith) h1)
  have hI := ((h env hcs (-2) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp47Algebra.r141c57, DefinedF, evalF, env, PowerExt.real, Interp.real,
    Function.update] at hI
  have hk := not_int (𝕜 := ℝ) (x := 2⁻¹) 1 2 (by norm_num) (by norm_num)
  exact hI.1.2.elim (by norm_num) hk

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem r141c57_counterexample_holdsF_complex : ¬Lp47Algebra.r141c57.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else if s = "a" ∨ s = "u" then 0 else 1
  have hcs : ∀ c ∈ Lp47Algebra.r141c57.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp47Algebra.r141c57, CondF, DefinedF, evalF, env, PowerExt.complex, Interp.complex]
  have hF : ∀ᶠ v in 𝓝 (-2 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      Lp47Algebra.r141c57.body := by
    have hn : ∀ᶠ x in 𝓝 (-2 : ℂ), x ≠ 0 ∧ 1 + x ≠ 0 :=
      (continuousAt_id.eventually_ne (by norm_num)).and
        ((continuousAt_const.add continuousAt_id).eventually_ne (by norm_num))
    simp only [Lp47Algebra.r141c57, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
      Function.update]
    simp
    refine ⟨⟨hn.mono fun x h => Or.inr ⟨h.1, 1, by simp⟩, hn.mono fun x h =>
      Or.inr (Or.inr ⟨h.2, -1, by simp⟩)⟩, ?_⟩
    have hc : ContinuousAt (fun x : ℂ => x * (1 + x)⁻¹) (-2) :=
      continuousAt_id.mul ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num))
    filter_upwards [hc.eventually (Complex.isOpen_slitPlane.eventually_mem (by norm_num))] with x hx
    rw [← Complex.cpow_neg_one] at hx
    exact Or.inl hx
  have hI := ((h env hcs (-2) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp47Algebra.r141c57, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
    Function.update] at hI
  have hk := not_int (𝕜 := ℂ) (x := 2⁻¹) 1 2 (by norm_num) (by norm_num)
  exact hI.1.2.elim (by simp [Complex.mem_slitPlane_iff]) hk

end OSR.Rubi.Section1_4_1
