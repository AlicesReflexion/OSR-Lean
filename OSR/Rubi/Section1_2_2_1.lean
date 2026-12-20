module

public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationRec6
public import OSR.Handoff.Lp48Algebra
public import OSR.Handoff.Lp49Algebra
public import OSR.Handoff.Lp51Algebra
public import OSR.IntegrationNum1.TrinomialProducts

@[expose] public section

/-! # RUBI §1.2.2.1: (a+b x^2+c x^4)^p

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only, and
counterexamples to release #3 and, over `ℂ`, release #10. Release numbers unless stated. -/

namespace OSR.Rubi.Section1_2_2_1

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec6.rubi1221r5 Lp48Algebra.r1221c3 Lp51Algebra.r1221c10
  Lp51Algebra.r1221c11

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
/-- #9: `(d + e x^n)^q (a + c x^(2 n))^(-q)` when `c d^2 + a e^2 = 0`, `d > 0` and `c < 0`. -/
private theorem r1221c9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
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
    AntiderivRecHoldsF I P "x" Lp49Algebra.r1221c9.conditions Lp49Algebra.r1221c9.body
      Lp49Algebra.r1221c9.result Lp49Algebra.r1221c9.integrals := by
  intro env hcs t hF
  simp [Lp49Algebra.r1221c9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hrel, hpq, ha, hd, hb⟩ := hcs
  obtain rfl : p = -q := by linear_combination hpq
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  obtain ⟨ha2, hr, ha0, hd0, hb2⟩ := signs d c (e ^ 2) ha hd hb
  have hs (x : 𝕜) (hx : P.powDefined x n) : a + c * P.pow x (2 * n) =
      -(c * (e ^ 2)⁻¹) * ((d + e * P.pow x n) * (d ^ 2 * (d ^ 2)⁻¹ * (2 * d -
        (d + e * P.pow x n)))) := by
    have key : a = -(d ^ 2 * c) * (e ^ 2)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hb2]
      linear_combination hrel
    have h1 := mul_inv_cancel₀ hb2
    rw [(double combine hx).2, mul_inv_cancel₀ (pow_ne_zero 2 ha0), key]
    linear_combination -c * P.pow x n ^ 2 * h1
  have he (y : 𝕜) : d ^ 2 * (d ^ 2)⁻¹ * (2 * d - (d + e * y)) = d + -e * y := by
    rw [mul_inv_cancel₀ (pow_ne_zero 2 ha0)]
    ring
  have hm (x : 𝕜) (hx : P.powDefined x n) (hc : P.powDefined (a + c * P.pow x (2 * n)) (-q)) :
      P.powDefined (d + -e * P.pow x n) (-q) ∧ P.pow (a + c * P.pow x (2 * n)) (-q) =
        P.pow (-(c * (e ^ 2)⁻¹)) (-q) *
          (P.pow (d + e * P.pow x n) (-q) * P.pow (d + -e * P.pow x n) (-q)) := by
    rw [hs x hx] at hc ⊢
    obtain ⟨h1, h2, -⟩ := posMul _ _ _ hr hc
    obtain ⟨-, h3, h4⟩ := factors _ _ _ _ ha2 ha h1
    rw [he] at h4
    rw [h2, he, (product d d e (-e) _ (-q) (Or.inr ha) (Or.inr ha) (by ring) h3 h4).2]
    exact ⟨h4, rfl⟩
  have hB (y : 𝕜) : d + -(e * y) = d + -e * y := by ring
  simp only [hB]
  have hN0 := hN.self_of_nhds
  have hA0 := hA.self_of_nhds
  have hC0 := hC.self_of_nhds
  have hz := K.ne_zero _ _ hA0
  have hr1 : -(e ^ 2 * c⁻¹) = (-(c * (e ^ 2)⁻¹))⁻¹ := by
    rw [inv_neg, mul_inv, inv_inv]
    ring
  obtain ⟨-, -, h5, h6⟩ := posMul _ _ _ hr (hs t hN0 ▸ hC0)
  rw [neg_neg] at h5 h6
  have hc1 := (combine (d + e * P.pow t n) ((0 : ℤ) : 𝕜) q (-1) (K.int_defined _ 0 hz) hA0).2
  rw [K.pow_int, zpow_zero, one_mul, zpow_neg_one, Int.cast_zero, zero_add, Int.cast_neg,
    Int.cast_one, mul_neg_one] at hc1
  refine ⟨⟨hN, (hN.and hC).mono fun x h => (hm x h.1 h.2).1⟩, fun Φ h1 =>
    ⟨⟨Or.inl hd0, hr1 ▸ h5⟩, ?_⟩⟩
  convert h1.const_mul (P.pow (-(e ^ 2 * c⁻¹)) q) using 1
  rw [(hm t hN0 hC0).2, hr1, h6, hc1]
  have hU : P.pow (d + e * P.pow t n) q ≠ 0 := by
    intro h0
    have h1 := (combine (d + e * P.pow t n) q q (-1) hA0 hA0).2
    rw [show q + q * ((-1 : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) by push_cast; ring, K.pow_int, h0] at h1
    simp at h1
  field_simp

theorem r1221c9_holdsF_real : Lp49Algebra.r1221c9.HoldsF .real :=
  r1221c9_holdsF Interp.real PowerExt.real PowerCalc.real
    real_combine real_product real_factors real_posMul real_signs

theorem r1221c9_holdsF_complex : Lp49Algebra.r1221c9.HoldsF .complex :=
  r1221c9_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_combine complex_product complex_factors complex_posMul complex_signs

/-- The factors of #10 over `ℝ`: `c / e^2 < 0`, so they cannot both be negative. -/
private theorem real_split (a c d e y p : ℝ) (hd : d ≠ 0) (he : e ≠ 0)
    (h1 : (∃ k, Interp.real.toInt? p = some k) ∨ Interp.real.lt 0 a)
    (h2 : (∃ k, Interp.real.toInt? p = some k) ∨ Interp.real.lt 0 d)
    (h3 : (∃ k, Interp.real.toInt? p = some k) ∨ Interp.real.lt c 0)
    (h : PowerExt.real.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p) :
    PowerExt.real.powDefined (d + e * y) p ∧ PowerExt.real.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
      PowerExt.real.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
        PowerExt.real.pow (d + e * y) p * PowerExt.real.pow (a * d⁻¹ + c * e⁻¹ * y) p := by
  have h0 := PowerCalc.real.ne_zero _ _ h
  by_cases hk : ∃ k, Interp.real.toInt? p = some k
  · obtain ⟨k, hk⟩ := hk
    obtain rfl := (Interp.real.toInt?_eq _ _).1 hk
    refine ⟨PowerCalc.real.int_defined _ k (left_ne_zero_of_mul h0),
      PowerCalc.real.int_defined _ k (right_ne_zero_of_mul h0), ?_⟩
    simp only [PowerCalc.real.pow_int, mul_zpow]
  · have ha := h1.resolve_left hk
    have hd1 := h2.resolve_left hk
    have hc := h3.resolve_left hk
    simp only [Interp.real] at ha hd1 hc
    have hm : 0 < (d + e * y) * (a * d⁻¹ + c * e⁻¹ * y) :=
      h.resolve_right fun ⟨_, k, hk'⟩ => hk ⟨k, (Interp.real.toInt?_eq _ _).2 hk'⟩
    have hz : 0 < d + e * y := by
      by_contra hz
      push Not at hz
      have e1 : a * d⁻¹ + c * e⁻¹ * y =
          a * d⁻¹ + (-c) * (e ^ 2)⁻¹ * d + (-c) * (e ^ 2)⁻¹ * (-(d + e * y)) := by
        field_simp; ring
      have h4 : 0 < (-c) * (e ^ 2)⁻¹ := mul_pos (by linarith) (by positivity)
      have : 0 ≤ a * d⁻¹ + c * e⁻¹ * y := by
        rw [e1]
        have := mul_nonneg h4.le (by linarith : 0 ≤ -(d + e * y))
        positivity
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    have hw := pos_of_mul_pos_right hm hz.le
    exact ⟨Or.inl hz, Or.inl hw, Real.mul_rpow hz.le hw.le⟩

omit [CharZero 𝕜] in
/-- #10: `a + b x^n + c x^(2 n) = (d + e x^n) (a / d + c x^n / e)` when `c d^2 - b d e + a e^2 =
  0`. -/
private theorem r1221c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (split' : ∀ a c d e y p : 𝕜, d ≠ 0 → e ≠ 0 → ((∃ k, I.toInt? p = some k) ∨ I.lt 0 a) →
      ((∃ k, I.toInt? p = some k) ∨ I.lt 0 d) → ((∃ k, I.toInt? p = some k) ∨ I.lt c 0) →
      P.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p →
      P.powDefined (d + e * y) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
        P.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
          P.pow (d + e * y) p * P.pow (a * d⁻¹ + c * e⁻¹ * y) p) :
    AntiderivRecHoldsF I P "x" Lp51Algebra.r1221c10Nondeg.conditions Lp51Algebra.r1221c10Nondeg.body
      Lp51Algebra.r1221c10Nondeg.result Lp51Algebra.r1221c10Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp51Algebra.r1221c10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hrel, h1, h2, h3, hd, he⟩ := hcs
  obtain ⟨⟨hN, hD⟩, -, hA⟩ := hF
  have split := fun y => split' a c d e y p hd he h1 h2 h3
  have eA (x : 𝕜) (hx : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(double combine hx).2]
    field_simp
    linear_combination -P.pow x n * hrel
  have hs (x : 𝕜) (h₁ : P.powDefined (d + e * P.pow x n) q)
      (h₂ : P.powDefined (d + e * P.pow x n) p) := by
    simpa using combine _ p q 1 h₂ h₁
  have hA' := (hN.and hA).mono fun x h => split (P.pow x n) (eA x h.1 ▸ h.2)
  refine ⟨⟨⟨hN, (hD.and hA').mono fun x h => (hs x h.1 h.2.1).1⟩, ⟨Or.inl hd, Or.inl he, hN⟩,
    hA'.mono fun x h => h.2.1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hs t hD.self_of_nhds hA'.self_of_nhds.1).2, eA t hN.self_of_nhds,
    hA'.self_of_nhds.2.2]
  ring

theorem r1221c10Nondeg_holdsF_real : Lp51Algebra.r1221c10Nondeg.HoldsF .real :=
  r1221c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    real_combine real_split

omit [CharZero 𝕜] in
/-- #11: `a + c x^(2 n) = (d + e x^n) (a / d + c x^n / e)` when `c d^2 + a e^2 = 0`. -/
private theorem r1221c11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r)
    (factors : ∀ a c z p : 𝕜, I.lt 0 a → I.lt 0 c →
      P.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p → I.lt 0 (a * c⁻¹) ∧
        P.powDefined z p ∧ P.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p) :
    AntiderivRecHoldsF I P "x" Lp51Algebra.r1221c11Nondeg.conditions Lp51Algebra.r1221c11Nondeg.body
      Lp51Algebra.r1221c11Nondeg.result Lp51Algebra.r1221c11Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp51Algebra.r1221c11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hrel, h1, h2, hd, he⟩ := hcs
  obtain ⟨⟨hN, hD⟩, -, hA⟩ := hF
  have split (y : 𝕜) (h : P.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p) :
      P.powDefined (d + e * y) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
        P.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
          P.pow (d + e * y) p * P.pow (a * d⁻¹ + c * e⁻¹ * y) p := by
    by_cases hk : ∃ k, I.toInt? p = some k
    · obtain ⟨k, hk⟩ := hk
      obtain rfl := (I.toInt?_eq _ _).1 hk
      have h0 := K.ne_zero _ _ h
      refine ⟨K.int_defined _ k (left_ne_zero_of_mul h0),
        K.int_defined _ k (right_ne_zero_of_mul h0), ?_⟩
      simp only [K.pow_int, mul_zpow]
    · have ha := h1.resolve_left hk
      have hd1 := h2.resolve_left hk
      have hc : c = -(a * e ^ 2 * (d ^ 2)⁻¹) := by field_simp; linear_combination hrel
      have e1 : a * d⁻¹ + c * e⁻¹ * y = a * (d ^ 2)⁻¹ * (2 * d - (d + e * y)) := by
        rw [hc]; field_simp; ring
      have e2 : a * d⁻¹ + -(a * (d ^ 2)⁻¹) * (e * y) = a * d⁻¹ + c * e⁻¹ * y := by
        rw [hc]; field_simp
      rw [e1] at h
      obtain ⟨hq, d1, d2⟩ := factors a d (d + e * y) p ha hd1 h
      rw [← e1] at d2
      have h3 := (product d (a * d⁻¹) 1 (-(a * (d ^ 2)⁻¹)) (e * y) p (Or.inr hd1) (Or.inr hq)
        (by field_simp; ring) (by rwa [one_mul]) (by rwa [e2])).2
      rw [one_mul, e2] at h3
      exact ⟨d1, d2, h3⟩
  have eA (x : 𝕜) (hx : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(double combine hx).2]
    field_simp
    linear_combination -P.pow x n * hrel
  have hs (x : 𝕜) (h₁ : P.powDefined (d + e * P.pow x n) q)
      (h₂ : P.powDefined (d + e * P.pow x n) p) := by
    simpa using combine _ p q 1 h₂ h₁
  have hA' := (hN.and hA).mono fun x h => split (P.pow x n) (eA x h.1 ▸ h.2)
  refine ⟨⟨⟨hN, (hD.and hA').mono fun x h => (hs x h.1 h.2.1).1⟩, ⟨Or.inl hd, Or.inl he, hN⟩,
    hA'.mono fun x h => h.2.1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hs t hD.self_of_nhds hA'.self_of_nhds.1).2, eA t hN.self_of_nhds,
    hA'.self_of_nhds.2.2]
  ring

theorem r1221c11Nondeg_holdsF_real : Lp51Algebra.r1221c11Nondeg.HoldsF .real :=
  r1221c11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    real_combine real_product real_factors

theorem r1221c11Nondeg_holdsF_complex : Lp51Algebra.r1221c11Nondeg.HoldsF .complex :=
  r1221c11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_combine complex_product complex_factors

/-- #5: raising a negative half-integer exponent of `a + b x^2 + c x^4`. -/
private theorem rubi1221r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1221r5Nondeg.conditions
      IntegrationNum1.rubi1221r5Nondeg.body
      IntegrationNum1.rubi1221r5Nondeg.result IntegrationNum1.rubi1221r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1221r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hD, -, -, ⟨ha, hp⟩, -⟩ := hcs
  have hQ0 := K.ne_zero _ _ hF.self_of_nhds
  have hQ := hF.mono fun x h => K.defined_add_one h
  refine ⟨hQ, fun Φ h1 => ⟨⟨hQ, Or.inl ⟨⟨ha, hp⟩, hD⟩⟩, ?_⟩⟩
  have d1 := K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hQ.self_of_nhds
    ((((hasDerivAt_pow 2 t).const_mul b).const_add a).add ((hasDerivAt_pow 4 t).const_mul c))
  have d2 : HasDerivAt (fun v => v * (b ^ 2 + -(2 * a * c) + b * c * v ^ 2))
      (b ^ 2 + -(2 * a * c) + 3 * b * c * t ^ 2) t :=
    ((hasDerivAt_id' t).mul (((hasDerivAt_pow 2 t).const_mul (b * c)).const_add _)).congr_deriv
      (by push_cast; ring)
  have ha0 := ha
  refine (((d2.mul d1).mul_const _).neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [K.pow_add_one p hQ0]
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = U
  generalize hs : b ^ 2 + -(4 * a * c) = s at *
  generalize hz : a + b * t ^ 2 + c * t ^ 4 = z at *
  field_simp
  push_cast
  subst hs hz
  ring

theorem rubi1221r5Nondeg_holdsF_real : IntegrationNum1.rubi1221r5Nondeg.HoldsF .real :=
  rubi1221r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1221r5Nondeg_holdsF_complex : IntegrationNum1.rubi1221r5Nondeg.HoldsF .complex :=
  rubi1221r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #3 with its nondegeneracy condition: at `a = n = u = 1`, `b = c = p = 0`, the integrand is `1`,
but the integral contains a power of `0`. -/
theorem r1221c3Nondeg_counterexample_holdsF_real :
    ¬Lp48Algebra.r1221c3Nondeg.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s =>
    if s = "a" ∨ s = "n" ∨ s = "u" then 1 else if s = "n2" then 2 else 0
  have hcs : ∀ c ∈ Lp48Algebra.r1221c3Nondeg.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp48Algebra.r1221c3Nondeg, CondF, DefinedF, evalF,
      PowerExt.real, Interp.real, env]
    exact ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp48Algebra.r1221c3Nondeg.body := by
    have hn : ∀ᶠ x in 𝓝 (1 : ℝ), x ≠ 0 := eventually_ne_nhds one_ne_zero
    simp [Lp48Algebra.r1221c3Nondeg, DefinedF, evalF,
      PowerExt.real, Interp.real, env,
      Function.update]
    exact ⟨hn.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hn.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp48Algebra.r1221c3Nondeg, DefinedF, evalF,
      PowerExt.real, Interp.real, env,
      Function.update] at hI

/-- The same constants over `ℂ`. -/
theorem r1221c3Nondeg_counterexample_holdsF_complex :
    ¬Lp48Algebra.r1221c3Nondeg.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s =>
    if s = "a" ∨ s = "n" ∨ s = "u" then 1 else if s = "n2" then 2 else 0
  have hcs : ∀ c ∈ Lp48Algebra.r1221c3Nondeg.conditions, CondF Interp.complex PowerExt.complex env
    c := by
    simp [Lp48Algebra.r1221c3Nondeg, CondF, DefinedF, evalF,
      PowerExt.complex, Interp.complex, env]
    exact ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp48Algebra.r1221c3Nondeg.body := by
    have hn : ∀ᶠ x in 𝓝 (1 : ℂ), x ≠ 0 := eventually_ne_nhds one_ne_zero
    simp [Lp48Algebra.r1221c3Nondeg, DefinedF, evalF,
      PowerExt.complex, Interp.complex, env,
      Function.update]
    exact ⟨hn.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hn.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp48Algebra.r1221c3Nondeg, DefinedF, evalF,
      PowerExt.complex, Interp.complex, env,
      Function.update] at hI

/-- #10 over `ℂ`: at `a = d = n = u = 1`, `b = 2 i`, `c = -1`, `e = i`, `p = 1/2` and `q = 0`, the
  rule
claims `sqrt (z^2) = sqrt z * sqrt z` for `z = 1 + i x`, which fails at `z = -1 + i`. -/
theorem r1221c10Nondeg_counterexample_holdsF_complex :
    ¬Lp51Algebra.r1221c10Nondeg.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "b" then 2 * Complex.I else if s = "c" then -1 else
    if s = "e" then Complex.I else if s = "n2" then 2 else if s = "p" then 1 / 2 else
    if s = "q" then 0 else 1
  let t : ℂ := 1 + 2 * Complex.I
  have hI2 := Complex.I_mul_I
  have ht : t ≠ 0 := fun h => by simpa [t] using congrArg Complex.re h
  have hz : 1 + Complex.I * t = -1 + Complex.I := by simp only [t]; linear_combination 2 * hI2
  have hz0 : 1 + Complex.I * t ≠ 0 := fun h => by simpa [hz] using congrArg Complex.im h
  have hw : 1 + 2 * Complex.I * t + -t ^ 2 = -2 * Complex.I := by simp only [t]; ring
  have hcs : ∀ c ∈ Lp51Algebra.r1221c10Nondeg.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [Lp51Algebra.r1221c10Nondeg, CondF, DefinedF, evalF, env, PowerExt.complex, Interp.complex]
    exact ⟨Or.inl ⟨2, (intValue?_eq _ _).2 (by norm_num)⟩, by linear_combination -2 * hI2⟩
  have hF : ∀ᶠ v in 𝓝 t, DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp51Algebra.r1221c10Nondeg.body := by
    simp [Lp51Algebra.r1221c10Nondeg, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
      Function.update]
    have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
    have hc : ContinuousAt (fun x : ℂ => 1 + Complex.I * x) t := by fun_prop
    have hc' : ContinuousAt (fun x : ℂ => 1 + 2 * Complex.I * x + -x ^ 2) t := by fun_prop
    exact ⟨⟨hx.mono fun x h => Or.inr ⟨h, 1, by simp⟩,
      (hc.eventually_ne hz0).mono fun x h => Or.inr ⟨h, 0, by simp⟩⟩,
      ⟨hx.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hx.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩,
      (hc'.eventually (Complex.isOpen_slitPlane.eventually_mem
        (by change 1 + 2 * Complex.I * t + -t ^ 2 ∈ _; rw [hw]; simp
          [Complex.mem_slitPlane_iff]))).mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ Lp51Algebra.r1221c10Nondeg.integrals,
      HasDerivAt (Φ i.1)
        (evalF Interp.complex PowerExt.complex (Function.update env "x" t) i.2) t := by
    refine ⟨fun _ v => evalF Interp.complex PowerExt.complex (Function.update env "x" t)
      ((Lp51Algebra.r1221c10Nondeg.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have h1 := hΦ _ List.mem_cons_self
  have hG := ((h env hcs t hF).2 Φ hΦ).2
  simp [Lp51Algebra.r1221c10Nondeg, evalF, recEnv, env, PowerExt.complex, Interp.complex,
    Function.update] at hG h1
  have he := hG.unique h1
  have hi : 1 + -(Complex.I ^ (-1 : ℂ) * t) = 1 + Complex.I * t := by
    rw [Complex.cpow_neg_one, Complex.inv_I]
    ring
  rw [hi, hw, hz, ← sq, Complex.cpow_ofNat_inv_pow] at he
  have hp : 0 ≤ ((-2 * Complex.I) ^ (2⁻¹ : ℂ)).re := by
    have ha : (Complex.log (-2 * Complex.I) * 2⁻¹).im = (-2 * Complex.I).arg / 2 := by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]
      ring
    rw [Complex.cpow_def_of_ne_zero (by simp), Complex.exp_re, ha]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    · linarith [Complex.neg_pi_lt_arg (-2 * Complex.I)]
    · linarith [Complex.arg_le_pi (-2 * Complex.I)]
  rw [he] at hp
  norm_num at hp

end OSR.Rubi.Section1_2_2_1
