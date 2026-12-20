module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp40Algebra
public import OSR.Handoff.Lp41AlgebraLinear
public import OSR.Handoff.Lp41AlgebraRepairs
public import OSR.Handoff.Lp49Algebra
public import OSR.Handoff.Lp51Algebra
public import OSR.Handoff.Lp52Algebra

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.2.7 and 1.1.2.9: powers of linear factors times `(a + b x^2)^p`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only, and
counterexamples to those that fail. Rubi release numbers. -/

namespace OSR.Rubi.Section1_1_2_Linear

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] Lp41Algebra.r1127c10 Lp41Algebra.r1129c6 Lp41Algebra.r1129c26
  Lp51Algebra.r1129c29

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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

private theorem real_posDefined (r p : ℝ) (h : Interp.real.lt 0 r) :
    PowerExt.real.powDefined r p := Or.inl h

private theorem complex_posDefined (r p : ℂ) (h : Interp.complex.lt 0 r) :
    PowerExt.complex.powDefined r p := Or.inl (Or.inl h.2.2)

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
/-- An even quadratic base `a + c v^2`. -/
private theorem hasDerivAt_even {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a c t p : 𝕜} (h : P.powDefined (a + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (a + c * v ^ 2) p)
      (p * P.pow (a + c * t ^ 2) p * (c * (2 * t)) / (a + c * t ^ 2)) t := by
  refine K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) h ?_
  simpa using ((hasDerivAt_pow 2 t).const_mul c).const_add a

/-- `-1` is not a nonnegative integer. -/
private theorem neg_one_neg : ¬∃ n : ℤ, intValue? (-1 : 𝕜) = some n ∧ 0 ≤ n := by
  rintro ⟨n, h, hn⟩
  have h1 : n = -1 := by exact_mod_cast ((intValue?_eq _ _).1 h).symm
  omega

private theorem square_defined (x : 𝕜) (q : Prop) :
    (∃ n, intValue? (2 : 𝕜) = some n ∧ (n < 0 → ¬x = 0)) ∨ q :=
  Or.inl ⟨2, (intValue?_eq _ _).2 (by norm_num), fun h => absurd h (by norm_num)⟩

omit [CharZero 𝕜] in
/-- 1.1.2.7 #10: the integral has one term when `b c^2 + a d^2 = 0` and `n + 2 p + 2 = 0`. -/
private theorem r1127c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Lp41AlgebraLinear.r1127c10Nondeg.conditions
      Lp41AlgebraLinear.r1127c10Nondeg.body
      Lp41AlgebraLinear.r1127c10Nondeg.result := by
  intro env hcs t hF
  simp [Lp41AlgebraLinear.r1127c10Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hn, ⟨hb, hc⟩, hn0⟩ := hcs
  obtain ⟨hL, hA⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hL, hAi⟩, Or.inl ⟨⟨hb, hc⟩, hn0⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_affine hL.self_of_nhds).const_mul d).mul
    (hasDerivAt_even K hAi.self_of_nhds)).mul_const _).neg.congr_deriv ?_
  rw [K.pow_add_one p hA0]
  have key : -(d * (n * d * (a + b * t ^ 2) + 2 * (p + 1) * b * t * (c + d * t))) =
      b * c * n * (c + d * t) := by
    linear_combination -d * b * t * (c + d * t) * hn - n * hrel
  generalize P.pow (c + d * t) n = X
  generalize P.pow (a + b * t ^ 2) p = U
  trans X * U * -(d * (n * d * (a + b * t ^ 2) + 2 * (p + 1) * b * t * (c + d * t))) /
      (b * c * n * (c + d * t))
  · generalize hz : a + b * t ^ 2 = z at hA0 ⊢
    generalize hw : c + d * t = w at hL0 ⊢
    field_simp
  · rw [key]
    generalize c + d * t = w at hL0 ⊢
    field_simp

theorem r1127c10Nondeg_holdsF_real : Lp41AlgebraLinear.r1127c10Nondeg.HoldsF .real :=
  r1127c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1127c10Nondeg_holdsF_complex : Lp41AlgebraLinear.r1127c10Nondeg.HoldsF .complex :=
  r1127c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #3: `d + e x = (e / g) (f + g x)` when `e f = d g` and `e / g > 0`. -/
private theorem r1129c3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (posMul : ∀ r z p : 𝕜, I.lt 0 r → P.powDefined (r * z) p → P.powDefined z p ∧
      P.pow (r * z) p = P.pow r p * P.pow z p ∧ P.powDefined r⁻¹ (-p) ∧
        P.pow r⁻¹ (-p) = P.pow r p)
    (posDefined : ∀ r p : 𝕜, I.lt 0 r → P.powDefined r p) :
    AntiderivRecHoldsF I P "x" Lp49Algebra.r1129c3.conditions Lp49Algebra.r1129c3.body
      Lp49Algebra.r1129c3.result Lp49Algebra.r1129c3.integrals := by
  intro env hcs t hF
  simp [Lp49Algebra.r1129c3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hg, hr⟩ := hcs
  have hg := K.ne_of_closed_neg_one hg
  obtain ⟨⟨hL, hM⟩, hA⟩ := hF
  have hs (x : 𝕜) : d + e * x = e * g⁻¹ * (f + g * x) := by
    field_simp
    linear_combination -hrel
  have hp (x : 𝕜) (h : P.powDefined (d + e * x) m) := posMul _ _ _ hr (hs x ▸ h)
  have hc (x : 𝕜) (h₁ : P.powDefined (d + e * x) m) (h₂ : P.powDefined (f + g * x) n) := by
    simpa using combine _ m n 1 (hp x h₁).1 h₂
  refine ⟨⟨(hL.and hM).mono fun x h => (hc x h.1 h.2).1, hA⟩, fun Φ h1 =>
    ⟨⟨Or.inl hg, posDefined _ _ hr⟩, ?_⟩⟩
  convert h1.const_mul (P.pow (e * g⁻¹) m) using 1
  rw [(hc t hL.self_of_nhds hM.self_of_nhds).2, hs, (hp t hL.self_of_nhds).2.1]
  ring

theorem r1129c3_holdsF_real : Lp49Algebra.r1129c3.HoldsF .real :=
  r1129c3_holdsF Interp.real PowerExt.real PowerCalc.real
    real_combine real_posMul real_posDefined

theorem r1129c3_holdsF_complex : Lp49Algebra.r1129c3.HoldsF .complex :=
  r1129c3_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_combine complex_posMul complex_posDefined

omit [CharZero 𝕜] in
/-- 1.1.2.9 #5: `(c + d x)^m (e + f x)^m = (c e + d f x^2)^m` when `d e + c f = 0`. -/
private theorem r1129c5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" Lp40Algebra.r1129c5.conditions Lp40Algebra.r1129c5.body
      Lp40Algebra.r1129c5.result Lp40Algebra.r1129c5.integrals := by
  intro env hcs t hF
  simp [Lp40Algebra.r1129c5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨rfl, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨hL, hM⟩, hA⟩ := hF
  have hs (x : 𝕜) : c * e + d * f * x ^ 2 = (c + d * x) * (e + f * x) := by
    linear_combination -x * hrel
  have hp (x : 𝕜) := product c e d f x m h1 h2 (by linear_combination hrel)
  simp only [hs]
  refine ⟨⟨(hL.and hM).mono fun x h => (hp x h.1 h.2).1, hA⟩, fun Φ h3 => ?_⟩
  rwa [(hp t hL.self_of_nhds hM.self_of_nhds).2] at h3

theorem r1129c5_holdsF_real : Lp40Algebra.r1129c5.HoldsF .real :=
  r1129c5_holdsF Interp.real PowerExt.real PowerCalc.real real_product

theorem r1129c5_holdsF_complex : Lp40Algebra.r1129c5.HoldsF .complex :=
  r1129c5_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_product

omit [CharZero 𝕜] in
/-- 1.1.2.9 #6: the integral has one term when `d e + c f = 0` and `b c e = a d f (2 m + 3)`. -/
private theorem r1129c6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Lp41AlgebraRepairs.r1129c6Nondeg.conditions
      Lp41AlgebraRepairs.r1129c6Nondeg.body
      Lp41AlgebraRepairs.r1129c6Nondeg.result := by
  intro env hcs t hF
  simp [Lp41AlgebraRepairs.r1129c6Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, hc, he⟩ := hcs
  obtain ⟨hL, hM⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hM0 := K.ne_zero _ _ hM.self_of_nhds
  have hLi := hL.mono fun x h => K.defined_add_one h
  have hMi := hM.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hLi, hMi⟩, Or.inl ⟨hc, he⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul a).mul (K.hasDerivAt_affine hLi.self_of_nhds)).mul
    (K.hasDerivAt_affine hMi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hL0, K.pow_add_one m hM0]
  have key : a * ((c + d * t) * (e + f * t) +
      t * (m + 1) * (d * (e + f * t) + f * (c + d * t))) = c * e * (a + b * t ^ 2) := by
    linear_combination a * t * (m + 2) * h1 - t ^ 2 * h2
  generalize P.pow (c + d * t) m = X
  generalize P.pow (e + f * t) m = Y
  trans X * Y * (a * ((c + d * t) * (e + f * t) +
      t * (m + 1) * (d * (e + f * t) + f * (c + d * t)))) / (c * e)
  · generalize c + d * t = z at hL0 ⊢
    generalize e + f * t = w at hM0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem r1129c6Nondeg_holdsF_real : Lp41AlgebraRepairs.r1129c6Nondeg.HoldsF .real :=
  r1129c6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1129c6Nondeg_holdsF_complex : Lp41AlgebraRepairs.r1129c6Nondeg.HoldsF .complex :=
  r1129c6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #26: the integral of a trinomial product that has one term. -/
private theorem r1129c26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Lp41AlgebraRepairs.r1129c26Nondeg.conditions
      Lp41AlgebraRepairs.r1129c26Nondeg.body
      Lp41AlgebraRepairs.r1129c26Nondeg.result := by
  intro env hcs t hF
  simp [Lp41AlgebraRepairs.r1129c26Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, -, ⟨hc, he⟩, hm⟩ := hcs
  obtain ⟨hL, hA⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hLi, hAi⟩, Or.inl ⟨⟨hc, he⟩, hm⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_affine hLi.self_of_nhds).const_mul (g ^ 2)).mul
    (hasDerivAt_even K hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one m hL0, K.pow_add_one p hA0]
  have key : g ^ 2 * ((m + 1) * e * (a + c * t ^ 2) + (p + 1) * (c * (2 * t)) * (d + e * t)) =
      c * e * (m + 2 * p + 3) * (f + g * t) ^ 2 := by
    linear_combination h2 + (2 * c * f + 2 * c * g * t) * h1
  generalize P.pow (d + e * t) m = X
  generalize P.pow (a + c * t ^ 2) p = U
  trans X * U * (g ^ 2 * ((m + 1) * e * (a + c * t ^ 2) +
      (p + 1) * (c * (2 * t)) * (d + e * t))) / (c * e * (m + 2 * p + 3))
  · generalize a + c * t ^ 2 = z at hA0 ⊢
    generalize d + e * t = w at hL0 ⊢
    generalize m + 2 * p + 3 = s at hm ⊢
    field_simp
  · rw [key]
    generalize m + 2 * p + 3 = s at hm ⊢
    field_simp

theorem r1129c26Nondeg_holdsF_real : Lp41AlgebraRepairs.r1129c26Nondeg.HoldsF .real :=
  r1129c26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1129c26Nondeg_holdsF_complex : Lp41AlgebraRepairs.r1129c26Nondeg.HoldsF .complex :=
  r1129c26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #29: `(a + c x^2) / (d + e x) = a / d + c x / e` when `c d^2 + a e^2 = 0`. -/
private theorem r1129c29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp51Algebra.r1129c29Nondeg.conditions Lp51Algebra.r1129c29Nondeg.body
      Lp51Algebra.r1129c29Nondeg.result Lp51Algebra.r1129c29Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp51Algebra.r1129c29Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, -, hd, he⟩ := hcs
  obtain ⟨⟨hM, hA⟩, hL⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hL0 := K.ne_of_closed_neg_one hL.self_of_nhds
  refine ⟨⟨⟨⟨Or.inl hd, Or.inl he⟩, hM⟩, hA.mono fun x h => K.defined_add_neg_one h⟩,
    fun Φ h1 => ?_⟩
  convert h1 using 1
  have key : (a * d⁻¹ + c * t * e⁻¹) * (d + e * t) = a + c * t ^ 2 := by
    field_simp
    linear_combination t * hrel
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (a + c * t ^ 2) p = U
  rw [← key] at hA0 ⊢
  have hw := left_ne_zero_of_mul hA0
  generalize a * d⁻¹ + c * t * e⁻¹ = w at *
  field_simp

theorem r1129c29Nondeg_holdsF_real : Lp51Algebra.r1129c29Nondeg.HoldsF .real :=
  r1129c29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1129c29Nondeg_holdsF_complex : Lp51Algebra.r1129c29Nondeg.HoldsF .complex :=
  r1129c29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.7 #3: at `b = 0`, the other constants `1` and `x = 1` the integrand is `2`, but the result
divides by `b`. -/
theorem r1127c3_counterexample_holdsF_real :
    ¬Lp52Algebra.r1127c3.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "b" then 0 else 1
  have hcs : ∀ c ∈ Lp52Algebra.r1127c3.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp52Algebra.r1127c3, env,
      PowerExt.real, Interp.real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp52Algebra.r1127c3.body := by
    simp [Lp52Algebra.r1127c3, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update]
    exact Filter.Eventually.of_forall fun x => square_defined x _
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Lp52Algebra.r1127c3, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update] at hG
  exact neg_one_neg hG.2

/-- The same constants over `ℂ`. -/
theorem r1127c3_counterexample_holdsF_complex :
    ¬Lp52Algebra.r1127c3.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "b" then 0 else 1
  have hcs : ∀ c ∈ Lp52Algebra.r1127c3.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp52Algebra.r1127c3, env,
      PowerExt.complex, Interp.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp52Algebra.r1127c3.body := by
    simp [Lp52Algebra.r1127c3, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update]
    exact Filter.Eventually.of_forall fun x => square_defined x _
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Lp52Algebra.r1127c3, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update] at hG
  exact neg_one_neg hG.2

end OSR.Rubi.Section1_1_2_Linear
