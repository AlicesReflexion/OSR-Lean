module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp39AlgebraRepairs
public import OSR.Handoff.Lp40Algebra
public import OSR.Handoff.Lp41AlgebraRepairs
public import OSR.Handoff.Lp42Algebra
public import OSR.Handoff.Lp44Algebra
public import OSR.Handoff.Lp45Algebra
public import OSR.Handoff.Lp45RepeatedQuadratic
public import OSR.Handoff.Lp46Algebra
public import OSR.Handoff.Lp51Algebra
public import OSR.Handoff.Lp52Algebra
public import OSR.Handoff.Lp54QuadraticRules
public import OSR.Handoff.Lp55QuadraticRules

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.2.1, 1.1.2.2, 1.1.2.3, 1.1.2.5 and 1.1.2.6: products of powers of `a + b
  x^2`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only, and
counterexamples to those that fail. Rubi release numbers. -/

namespace OSR.Rubi.Section1_1_2_Even

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] Lp54Quadratic.raiseRule Lp39NewAlgebra.oddQuadratic Lp41Algebra.r1122c3
  Lp55Quadratic.affine Lp44Algebra.r1125c10 Lp46Algebra.r1125c31 Lp46Algebra.r1125c32
  Lp45RepeatedQuadratic.source Lp45Algebra.r1126c13 Lp45Algebra.r1126c14

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The exponents ruled out by the order conditions. -/
private theorem real_signs (p : ℝ) : (Interp.real.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
    (Interp.real.lt p (-1) → p + 1 ≠ 0) := by
  simp only [Interp.real]
  exact ⟨fun h => ⟨h.ne', by positivity, by positivity⟩,
    fun h h0 => by linarith⟩

private theorem complex_signs (p : ℂ) :
    (Interp.complex.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (Interp.complex.lt p (-1) → p + 1 ≠ 0) := by
  simp only [Interp.complex]
  refine ⟨fun h => ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩, fun h h0 => ?_⟩ <;>
    have h1 := congrArg Complex.re h0 <;> have h2 := h.2.2 <;> simp at h1 h2 <;> linarith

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

private theorem real_square_pos : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x ^ 2 :=
  (continuous_pow 2).continuousAt.eventually (lt_mem_nhds (by norm_num))

private theorem complex_square_pos : ∀ᶠ x in 𝓝 (1 : ℂ), x ^ 2 ∈ Complex.slitPlane :=
  (continuous_pow 2).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

omit [CharZero 𝕜] in
/-- 1.1.2.1 #5: lowering the exponent of `a + b x^2`. -/
private theorem lower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    AntiderivRecHoldsF I P "x" Lp54Quadratic.lower.conditions Lp54Quadratic.lower.body
      Lp54Quadratic.lower.result Lp54Quadratic.lower.integrals := by
  intro env hcs t hF
  simp [Lp54Quadratic.lower, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, -⟩ := hcs
  obtain ⟨-, h2, -⟩ := (signs p).1 hp
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  refine ⟨hF.mono fun x h => K.defined_add_neg_one h, fun Φ h1 => ⟨⟨hF, Or.inl h2⟩, ?_⟩⟩
  refine ((((hasDerivAt_id' t).mul (hasDerivAt_even K hF.self_of_nhds)).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one p hF0]
  generalize hs : 2 * p + 1 = s at h2 ⊢
  generalize hz : a + b * t ^ 2 = z at hF0 ⊢
  field_simp
  subst hz hs
  ring

theorem lower_holdsF_real : Lp54Quadratic.lower.HoldsF .real :=
  lower_holdsF Interp.real PowerExt.real PowerCalc.real real_signs

theorem lower_holdsF_complex : Lp54Quadratic.lower.HoldsF .complex :=
  lower_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_signs

/-- 1.1.2.1 #9: raising the exponent of `a + b x^2`. -/
private theorem fixed_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    AntiderivRecHoldsF I P "x" Lp54Quadratic.fixed.conditions Lp54Quadratic.fixed.body
      Lp54Quadratic.fixed.result Lp54Quadratic.fixed.integrals := by
  intro env hcs t hF
  simp [Lp54Quadratic.fixed, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, -, ha⟩ := hcs
  have h2 := (signs p).2 hp
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hFi := hF.mono fun x h => K.defined_add_one h
  refine ⟨hFi, fun Φ h1 => ⟨⟨hFi, Or.inl ⟨ha, h2⟩⟩, ?_⟩⟩
  refine ((((hasDerivAt_id' t).mul (hasDerivAt_even K hFi.self_of_nhds)).mul_const _).neg.add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one p hF0]
  field_simp
  ring

theorem fixed_holdsF_real : Lp54Quadratic.fixed.HoldsF .real :=
  fixed_holdsF Interp.real PowerExt.real PowerCalc.real real_signs

theorem fixed_holdsF_complex : Lp54Quadratic.fixed.HoldsF .complex :=
  fixed_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_signs

/-- 1.1.2.2 #2: the power rule for `x (a + b x^2)^p`. -/
private theorem oddQuadraticNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Lp39AlgebraRepairs.oddQuadraticNondeg.conditions
      Lp39AlgebraRepairs.oddQuadraticNondeg.body
      Lp39AlgebraRepairs.oddQuadraticNondeg.result := by
  intro env hcs t hF
  simp [Lp39AlgebraRepairs.oddQuadraticNondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, hb⟩ := hcs
  have h2 : p + 1 ≠ 0 := fun h => hp (by linear_combination h)
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hFi := hF.mono fun x h => K.defined_add_one h
  refine ⟨⟨hFi, Or.inl ⟨hb, h2⟩⟩, ?_⟩
  refine ((hasDerivAt_even K hFi.self_of_nhds).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hF0]
  field_simp

theorem oddQuadraticNondeg_holdsF_real : Lp39AlgebraRepairs.oddQuadraticNondeg.HoldsF .real :=
  oddQuadraticNondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem oddQuadraticNondeg_holdsF_complex : Lp39AlgebraRepairs.oddQuadraticNondeg.HoldsF .complex :=
  oddQuadraticNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.2 #3: the integral has one term when `m + 2 p + 3 = 0`. -/
private theorem r1122c3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Lp41AlgebraRepairs.r1122c3Nondeg.conditions
      Lp41AlgebraRepairs.r1122c3Nondeg.body
      Lp41AlgebraRepairs.r1122c3Nondeg.result := by
  intro env hcs t hF
  simp [Lp41AlgebraRepairs.r1122c3Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hmp, -, ⟨ha, hc⟩, hm⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  have ht := right_ne_zero_of_mul hX0
  refine ⟨⟨⟨hXi, hAi⟩, Or.inl ⟨⟨ha, hc⟩, hm⟩⟩, ?_⟩
  refine (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (hasDerivAt_even K hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hA0, K.pow_add_one m hX0]
  have key : (m + 1) * (a + b * t ^ 2) + (p + 1) * (b * (2 * t)) * t = a * (m + 1) := by
    linear_combination b * t ^ 2 * hmp
  generalize P.pow (a + b * t ^ 2) p = U
  generalize P.pow (c * t) m = X
  trans X * U * ((m + 1) * (a + b * t ^ 2) + (p + 1) * (b * (2 * t)) * t) / (a * (m + 1))
  · generalize a + b * t ^ 2 = z at hA0 ⊢
    field_simp
  · rw [key]
    field_simp

theorem r1122c3Nondeg_holdsF_real : Lp41AlgebraRepairs.r1122c3Nondeg.HoldsF .real :=
  r1122c3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1122c3Nondeg_holdsF_complex : Lp41AlgebraRepairs.r1122c3Nondeg.HoldsF .complex :=
  r1122c3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.2 #30: lowering the exponent of `a + b x^2` when `m + 1 = -2 p`. -/
private theorem resonant_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    AntiderivRecHoldsF I P "x" Lp55Quadratic.resonant.conditions Lp55Quadratic.resonant.body
      Lp55Quadratic.resonant.result Lp55Quadratic.resonant.integrals := by
  intro env hcs t hF
  simp [Lp55Quadratic.resonant, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hmp, hp⟩ := hcs
  obtain ⟨hp0, -⟩ := (signs p).1 hp
  obtain rfl : m = -2 * p - 1 := by linear_combination 2 * hmp
  obtain ⟨hX, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hm : -2 * p - 1 + 1 ≠ 0 := by
    rw [sub_add_cancel]
    exact mul_ne_zero (neg_ne_zero.2 two_ne_zero) hp0
  refine ⟨⟨hX.mono fun x h => K.defined_add_two h, hA.mono fun x h => K.defined_add_neg_one h⟩,
    fun Φ h1 => ⟨⟨⟨hXi, hA⟩, Or.inl hm⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_var hXi.self_of_nhds).mul
    (hasDerivAt_even K hA.self_of_nhds)).mul_const _).add (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hX0, K.pow_add_two _ hX0, K.pow_add_neg_one p hA0]
  field_simp
  ring

theorem resonant_holdsF_real : Lp55Quadratic.resonant.HoldsF .real :=
  resonant_holdsF Interp.real PowerExt.real PowerCalc.real real_signs

theorem resonant_holdsF_complex : Lp55Quadratic.resonant.HoldsF .complex :=
  resonant_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_signs

omit [CharZero 𝕜] in
/-- 1.1.2.3 #5: `(a + b x^2)^p (c + d x^2)^p = (a c + b d x^4)^p` when `b c + a d = 0`. -/
private theorem r1123c5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" Lp40Algebra.r1123c5.conditions Lp40Algebra.r1123c5.body
      Lp40Algebra.r1123c5.result Lp40Algebra.r1123c5.integrals := by
  intro env hcs t hF
  simp [Lp40Algebra.r1123c5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hrel, h1, h2⟩ := hcs
  obtain ⟨hA, hC⟩ := hF
  have hs (x : 𝕜) : a * c + b * d * P.pow x 4 = (a + b * x ^ 2) * (c + d * x ^ 2) := by
    rw [show P.pow x 4 = x ^ 4 by exact_mod_cast K.pow_int x 4]
    linear_combination -x ^ 2 * hrel
  have hp (x : 𝕜) := product a c b d (x ^ 2) p h1 h2 (by linear_combination hrel)
  simp only [hs]
  refine ⟨(hA.and hC).mono fun x h => (hp x h.1 h.2).1, fun Φ h3 => ?_⟩
  rwa [(hp t hA.self_of_nhds hC.self_of_nhds).2] at h3

theorem r1123c5_holdsF_real : Lp40Algebra.r1123c5.HoldsF .real :=
  r1123c5_holdsF Interp.real PowerExt.real PowerCalc.real real_product

theorem r1123c5_holdsF_complex : Lp40Algebra.r1123c5.HoldsF .complex :=
  r1123c5_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_product

omit [CharZero 𝕜] in
/-- 1.1.2.3 #6: lowering both exponents when `b c + a d = 0`. -/
private theorem pair_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    AntiderivRecHoldsF I P "x" Lp55Quadratic.pair.conditions Lp55Quadratic.pair.body
      Lp55Quadratic.pair.result Lp55Quadratic.pair.integrals := by
  intro env hcs t hF
  simp [Lp55Quadratic.pair, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hp⟩ := hcs
  obtain ⟨-, -, h4⟩ := (signs p).1 hp
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  refine ⟨⟨hA.mono fun x h => K.defined_add_neg_one h, hC.mono fun x h =>
    K.defined_add_neg_one h⟩, fun Φ h1 => ⟨⟨⟨hA, hC⟩, Or.inl h4⟩, ?_⟩⟩
  refine (((((hasDerivAt_id' t).mul (hasDerivAt_even K hA.self_of_nhds)).mul
    (hasDerivAt_even K hC.self_of_nhds)).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one p hA0, K.pow_add_neg_one p hC0]
  have key : (a + b * t ^ 2) * (c + d * t ^ 2) + 2 * p * t ^ 2 *
      (b * (c + d * t ^ 2) + d * (a + b * t ^ 2)) + 4 * a * c * p =
        (a + b * t ^ 2) * (c + d * t ^ 2) * (4 * p + 1) := by
    linear_combination -2 * p * t ^ 2 * hrel
  generalize P.pow (a + b * t ^ 2) p = U
  generalize P.pow (c + d * t ^ 2) p = V
  trans U * V * ((a + b * t ^ 2) * (c + d * t ^ 2) + 2 * p * t ^ 2 *
      (b * (c + d * t ^ 2) + d * (a + b * t ^ 2)) + 4 * a * c * p) /
        ((a + b * t ^ 2) * (c + d * t ^ 2) * (4 * p + 1))
  · generalize hz : a + b * t ^ 2 = z at hA0 ⊢
    generalize hw : c + d * t ^ 2 = w at hC0 ⊢
    generalize hs : 4 * p + 1 = s at h4 ⊢
    field_simp
    ring
  · rw [key]
    generalize hz : a + b * t ^ 2 = z at hA0 ⊢
    generalize hw : c + d * t ^ 2 = w at hC0 ⊢
    generalize hs : 4 * p + 1 = s at h4 ⊢
    field_simp

theorem pair_holdsF_real : Lp55Quadratic.pair.HoldsF .real :=
  pair_holdsF Interp.real PowerExt.real PowerCalc.real real_signs

theorem pair_holdsF_complex : Lp55Quadratic.pair.HoldsF .complex :=
  pair_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_signs

omit [CharZero 𝕜] in
/-- 1.1.2.3 #20: reducing `c + d x^2` to a constant. -/
private theorem affineFixed_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp55Quadratic.affineFixed.conditions Lp55Quadratic.affineFixed.body
      Lp55Quadratic.affineFixed.result Lp55Quadratic.affineFixed.integrals := by
  intro env hcs t hF
  simp [Lp55Quadratic.affineFixed, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hp, hb⟩ := hcs
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hFi := hF.mono fun x h => K.defined_add_one h
  refine ⟨hF, fun Φ h1 => ⟨⟨hFi, Or.inl ⟨hb, hp⟩⟩, ?_⟩⟩
  refine (((((hasDerivAt_id' t).const_mul d).mul (hasDerivAt_even K hFi.self_of_nhds)).mul_const
    _).add (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one p hF0]
  generalize hs : 2 * p + 3 = s at hp ⊢
  generalize hz : a + b * t ^ 2 = z at hF0 ⊢
  field_simp
  subst hz hs
  ring

theorem affineFixed_holdsF_real : Lp55Quadratic.affineFixed.HoldsF .real :=
  affineFixed_holdsF Interp.real PowerExt.real PowerCalc.real

theorem affineFixed_holdsF_complex : Lp55Quadratic.affineFixed.HoldsF .complex :=
  affineFixed_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.5 #10: `(e + f x^2) / (c + d x^2)` in partial fractions. -/
private theorem r1125c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp44Algebra.r1125c10Nondeg.conditions Lp44Algebra.r1125c10Nondeg.body
      Lp44Algebra.r1125c10Nondeg.result Lp44Algebra.r1125c10Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp44Algebra.r1125c10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hA, hC⟩ := hF
  have hC0 := K.ne_of_closed_neg_one hC.self_of_nhds
  refine ⟨⟨hA, hC⟩, fun Φ h1 h2 => ⟨Or.inl hcs, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  field_simp
  ring

theorem r1125c10Nondeg_holdsF_real : Lp44Algebra.r1125c10Nondeg.HoldsF .real :=
  r1125c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1125c10Nondeg_holdsF_complex : Lp44Algebra.r1125c10Nondeg.HoldsF .complex :=
  r1125c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.5 #11: the factor `e + f x^2` is distributed. -/
private theorem r1125c11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp44Algebra.r1125c11.conditions Lp44Algebra.r1125c11.body
      Lp44Algebra.r1125c11.result Lp44Algebra.r1125c11.integrals := by
  intro env _ t hF
  simp [Lp44Algebra.r1125c11, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  refine ⟨hF, fun Φ h1 h2 => ?_⟩
  exact ((h1.const_mul _).add (h2.const_mul _)).congr_deriv (by ring)

theorem r1125c11_holdsF_real : Lp44Algebra.r1125c11.HoldsF .real :=
  r1125c11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1125c11_holdsF_complex : Lp44Algebra.r1125c11.HoldsF .complex :=
  r1125c11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.5 #31: raising the exponent of `a + b x^2` and lowering that of `c + d x^2`. -/
private theorem r1125c31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp46Algebra.r1125c31Nondeg.conditions Lp46Algebra.r1125c31Nondeg.body
      Lp46Algebra.r1125c31Nondeg.result Lp46Algebra.r1125c31Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp46Algebra.r1125c31Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hb⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨⟨hAi, hCi⟩, hE⟩, ⟨hA, hCi⟩, hE⟩, fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hC0]
  field_simp
  ring

theorem r1125c31Nondeg_holdsF_real : Lp46Algebra.r1125c31Nondeg.HoldsF .real :=
  r1125c31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1125c31Nondeg_holdsF_complex : Lp46Algebra.r1125c31Nondeg.HoldsF .complex :=
  r1125c31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.5 #32: raising one of the first two exponents. -/
private theorem r1125c32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp46Algebra.r1125c32Nondeg.conditions Lp46Algebra.r1125c32Nondeg.body
      Lp46Algebra.r1125c32Nondeg.result Lp46Algebra.r1125c32Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp46Algebra.r1125c32Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hb⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hA, hCi⟩, hE⟩, ⟨hAi, hC⟩, hE⟩, fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize hs : b * c + -(a * d) = s at *
  field_simp
  rw [← hs]
  ring

theorem r1125c32Nondeg_holdsF_real : Lp46Algebra.r1125c32Nondeg.HoldsF .real :=
  r1125c32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1125c32Nondeg_holdsF_complex : Lp46Algebra.r1125c32Nondeg.HoldsF .complex :=
  r1125c32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.6 #1: the substitution `u = x^2` when `(m - 1) / 2` is an integer. -/
private theorem r1126c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp42Algebra.r1126c1.conditions Lp42Algebra.r1126c1.body
      Lp42Algebra.r1126c1.result Lp42Algebra.r1126c1.integrals Lp42Algebra.r1126c1.substs := by
  intro env hcs t hF
  simp [Lp42Algebra.r1126c1, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨⟨hX, hA⟩, hC⟩, hE⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    rw [← hk]
    field_simp
    ring
  have he : t ^ (2 * k + 1) = (t ^ 2) ^ k * t := by
    rw [zpow_add₀ ht, zpow_mul, zpow_one]
    norm_cast
  rw [hk]
  refine ⟨⟨⟨⟨K.int_defined_nhds (pow_ne_zero 2 ht) k, K.defined_affine_nhds hA.self_of_nhds⟩,
    K.defined_affine_nhds hC.self_of_nhds⟩, K.defined_affine_nhds hE.self_of_nhds⟩,
    fun Φ h1 => ?_⟩
  convert (h1.comp t (hasDerivAt_pow 2 t)).const_mul 2⁻¹ using 1
  · rfl
  rw [hm, K.pow_int, K.pow_int, he]
  push_cast
  field_simp

theorem r1126c1_holdsF_real : Lp42Algebra.r1126c1.HoldsF .real :=
  r1126c1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1126c1_holdsF_complex : Lp42Algebra.r1126c1.HoldsF .complex :=
  r1126c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #13: the factor `e + f x^2` is distributed when `e^2 = g^2` or `f = 0`. -/
private theorem r1126c13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp45Algebra.r1126c13Nondeg.conditions Lp45Algebra.r1126c13Nondeg.body
      Lp45Algebra.r1126c13Nondeg.result Lp45Algebra.r1126c13Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp45Algebra.r1126c13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hg⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  refine ⟨⟨⟨⟨hX, hA⟩, hC⟩, ⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 he), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two m hX0]
  have key : f * (e ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    rcases hg with hg | rfl
    · rw [mul_pow, ← hg]
      field_simp
    · simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q * key

theorem r1126c13Nondeg_holdsF_real : Lp45Algebra.r1126c13Nondeg.HoldsF .real :=
  r1126c13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1126c13Nondeg_holdsF_complex : Lp45Algebra.r1126c13Nondeg.HoldsF .complex :=
  r1126c13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #14: one factor of an integer power of `e + f x^2` is distributed when `e^2 = g^2` or
  `f = 0`. -/
private theorem r1126c14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp45Algebra.r1126c14Nondeg.conditions Lp45Algebra.r1126c14Nondeg.body
      Lp45Algebra.r1126c14Nondeg.result Lp45Algebra.r1126c14Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp45Algebra.r1126c14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, he, hg⟩ := hcs
  obtain ⟨⟨⟨hX, hA⟩, hC⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hEi := hE.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨⟨⟨hX, hA⟩, hC⟩, hEi⟩, ⟨⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩, hEi⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 he), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  have h3 : P.pow (e + f * t ^ 2) r = P.pow (e + f * t ^ 2) (r + -1) * (e + f * t ^ 2) := by
    rw [K.pow_add_neg_one r hE0]
    field_simp
  rw [K.pow_add_two m hX0, h3]
  have key : f * (e ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    rcases hg with hg | rfl
    · rw [mul_pow, ← hg]
      field_simp
    · simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q *
    P.pow (e + f * t ^ 2) (r + -1) * key

theorem r1126c14Nondeg_holdsF_real : Lp45Algebra.r1126c14Nondeg.HoldsF .real :=
  r1126c14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1126c14Nondeg_holdsF_complex : Lp45Algebra.r1126c14Nondeg.HoldsF .complex :=
  r1126c14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.6 #7: raising the exponent of `a + b x^2` next to `e + f x^2`. -/
private theorem fixed6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    AntiderivRecHoldsF I P "x" Lp45RepeatedQuadratic.fixed.conditions
      Lp45RepeatedQuadratic.fixed.body
      Lp45RepeatedQuadratic.fixed.result Lp45RepeatedQuadratic.fixed.integrals := by
  intro env hcs t hF
  simp [Lp45RepeatedQuadratic.fixed, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, ⟨ha, hg⟩, hs⟩ := hcs
  have h2 := (signs p).2 hp
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have ht := right_ne_zero_of_mul hX0
  refine ⟨⟨⟨hX, hAi⟩, hC⟩, fun Φ h1 => ⟨⟨⟨⟨⟨hXi, hAi⟩, hCi⟩, Or.inl ⟨⟨⟨ha, hg⟩, hs⟩, h2⟩⟩,
    Or.inl ⟨⟨ha, hs⟩, h2⟩⟩, ?_⟩⟩
  refine (((((K.hasDerivAt_scale hXi.self_of_nhds).const_mul _).mul
    (hasDerivAt_even K hAi.self_of_nhds)).mul (hasDerivAt_even K hCi.self_of_nhds)).mul_const
      _ |>.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow (a + b * t ^ 2) p = U
  generalize P.pow (c + d * t ^ 2) q = V
  generalize hs' : b * c + -(a * d) = s at *
  generalize hz : a + b * t ^ 2 = z at hA0 ⊢
  generalize hw : c + d * t ^ 2 = w at hC0 ⊢
  field_simp
  subst hs' hz hw
  ring

theorem fixed6_holdsF_real : Lp45RepeatedQuadratic.fixed.HoldsF .real :=
  fixed6_holdsF Interp.real PowerExt.real PowerCalc.real real_signs

theorem fixed6_holdsF_complex : Lp45RepeatedQuadratic.fixed.HoldsF .complex :=
  fixed6_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_signs

/-- 1.1.2.1 #2: at `a = 0`, `b = 1` and `x = 1` the integrand is a power of `1`, but the result
divides by `a`. -/
theorem r1121c2_counterexample_holdsF_real :
    ¬Lp52Algebra.r1121c2.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 0 else 1
  have hcs : ∀ c ∈ Lp52Algebra.r1121c2.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp52Algebra.r1121c2, env,
      PowerExt.real, Interp.real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp52Algebra.r1121c2.body := by
    simp [Lp52Algebra.r1121c2, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update]
    refine ⟨⟨Filter.Eventually.of_forall fun x => square_defined x _,
      real_square_pos.mono fun x h => Or.inr (Or.inl h)⟩,
      real_square_pos.mono fun x h => Or.inr (Or.inr ⟨?_, -1, by simp⟩)⟩
    exact (Real.rpow_pos_of_pos h _).ne'
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Lp52Algebra.r1121c2, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update] at hG
  exact neg_one_neg hG.2

/-- The same constants over `ℂ`. -/
theorem r1121c2_counterexample_holdsF_complex :
    ¬Lp52Algebra.r1121c2.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 0 else 1
  have hcs : ∀ c ∈ Lp52Algebra.r1121c2.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp52Algebra.r1121c2, env,
      PowerExt.complex, Interp.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp52Algebra.r1121c2.body := by
    simp [Lp52Algebra.r1121c2, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update]
    refine ⟨⟨Filter.Eventually.of_forall fun x => square_defined x _,
      complex_square_pos.mono fun x h => Or.inr (Or.inl h)⟩,
      complex_square_pos.mono fun x h => Or.inr (Or.inr ⟨?_, -1, by simp⟩)⟩
    rintro rfl
    simp at h
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Lp52Algebra.r1121c2, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update] at hG
  exact neg_one_neg hG.2

/-- 1.1.2.1 #3: the same at `p = -5/2`. -/
theorem halfRaise_counterexample_holdsF_real :
    ¬Lp54Quadratic.halfRaise.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "p" then -5 / 2 else 1
  have hcs : ∀ c ∈ Lp54Quadratic.halfRaise.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp54Quadratic.halfRaise, CondF, DefinedF, evalF, env,
      PowerExt.real, Interp.real]
    rw [Real.rpow_neg_one]
    exact ⟨⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩, by norm_num⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp54Quadratic.halfRaise.body := by
    simp [Lp54Quadratic.halfRaise, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update]
    exact ⟨Filter.Eventually.of_forall fun x => square_defined x _,
      real_square_pos.mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℝ → ℝ, ∀ i ∈ Lp54Quadratic.halfRaise.integrals,
      HasDerivAt (Φ i.1)
        (evalF Interp.real PowerExt.real (Function.update env "x" (1)) i.2) (1) := by
    refine ⟨fun _ v => evalF Interp.real PowerExt.real (Function.update env "x" (1))
      ((Lp54Quadratic.halfRaise.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs (1) hF).2 Φ hΦ).1.self_of_nhds
  simp [Lp54Quadratic.halfRaise, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      recEnv, Function.update] at hG
  exact neg_one_neg hG

/-- The same constants over `ℂ`. -/
theorem halfRaise_counterexample_holdsF_complex :
    ¬Lp54Quadratic.halfRaise.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "p" then -5 / 2 else 1
  have hcs : ∀ c ∈ Lp54Quadratic.halfRaise.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Quadratic.halfRaise, CondF, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex]
    rw [Complex.cpow_neg_one]
    exact ⟨⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩, by norm_num, by norm_num⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Quadratic.halfRaise.body := by
    simp [Lp54Quadratic.halfRaise, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update]
    exact ⟨Filter.Eventually.of_forall fun x => square_defined x _,
      complex_square_pos.mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ Lp54Quadratic.halfRaise.integrals,
      HasDerivAt (Φ i.1)
        (evalF Interp.complex PowerExt.complex (Function.update env "x" (1)) i.2) (1) := by
    refine ⟨fun _ v => evalF Interp.complex PowerExt.complex (Function.update env "x" (1))
      ((Lp54Quadratic.halfRaise.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs (1) hF).2 Φ hΦ).1.self_of_nhds
  simp [Lp54Quadratic.halfRaise, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      recEnv, Function.update] at hG
  exact neg_one_neg hG

/-- 1.1.2.3 #16: at `a = d = 0`, `b = c = 1`, `p = -3/2`, `q = -1` and `x = 1` the integrand is a
power of `1`, but the result divides by `a c`. -/
theorem r1123c16_counterexample_holdsF_real :
    ¬Lp51Algebra.r1123c16.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else if
    s = "q" then -1 else 1
  have hcs : ∀ c ∈ Lp51Algebra.r1123c16.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp51Algebra.r1123c16, CondF, DefinedF, evalF, env,
      PowerExt.real, Interp.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp51Algebra.r1123c16.body := by
    simp [Lp51Algebra.r1123c16, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => square_defined x _,
      real_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => square_defined x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Lp51Algebra.r1123c16, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update] at hG
  exact neg_one_neg hG

/-- The same constants over `ℂ`. -/
theorem r1123c16_counterexample_holdsF_complex :
    ¬Lp51Algebra.r1123c16.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else if
    s = "q" then -1 else 1
  have hcs : ∀ c ∈ Lp51Algebra.r1123c16.conditions, CondF Interp.complex PowerExt.complex env c :=
    by
    simp [Lp51Algebra.r1123c16, CondF, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp51Algebra.r1123c16.body := by
    simp [Lp51Algebra.r1123c16, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => square_defined x _,
      complex_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => square_defined x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Lp51Algebra.r1123c16, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update] at hG
  exact neg_one_neg hG

/-- 1.1.2.3 #18: the same constants. -/
theorem r1123c18_counterexample_holdsF_real :
    ¬Lp52Algebra.r1123c18.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else 1
  have hcs : ∀ c ∈ Lp52Algebra.r1123c18.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp52Algebra.r1123c18, CondF, DefinedF, evalF, env,
      PowerExt.real, Interp.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp52Algebra.r1123c18.body := by
    simp [Lp52Algebra.r1123c18, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => square_defined x _,
      real_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => square_defined x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Lp52Algebra.r1123c18, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update] at hG
  exact neg_one_neg hG

/-- The same constants over `ℂ`. -/
theorem r1123c18_counterexample_holdsF_complex :
    ¬Lp52Algebra.r1123c18.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else 1
  have hcs : ∀ c ∈ Lp52Algebra.r1123c18.conditions, CondF Interp.complex PowerExt.complex env c :=
    by
    simp [Lp52Algebra.r1123c18, CondF, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp52Algebra.r1123c18.body := by
    simp [Lp52Algebra.r1123c18, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => square_defined x _,
      complex_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => square_defined x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Lp52Algebra.r1123c18, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update] at hG
  exact neg_one_neg hG

/-- 1.1.2.6 #19: at `g = -1`, `m = -1/2`, `a = c = e = f = 1`, `b = d = p = q = 0` and `x = -1` the
integrand contains `(g x)^m`, a power of `1`, but the second integral contains a power of `x`. -/
theorem r1126c19Nondeg_counterexample_holdsF_real :
    ¬Lp46Algebra.r1126c19Nondeg.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "b" ∨ s = "d" ∨ s = "p" ∨ s = "q" then 0 else
    if s = "g" then -1 else if s = "m" then -1 / 2 else 1
  have hcs : ∀ c ∈ Lp46Algebra.r1126c19Nondeg.conditions, CondF Interp.real PowerExt.real env c :=
    by
    simp [Lp46Algebra.r1126c19Nondeg, Lp46Algebra.r1126c19, CondF, DefinedF, evalF, env,
      PowerExt.real, Interp.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp46Algebra.r1126c19Nondeg.body := by
    simp [Lp46Algebra.r1126c19Nondeg, Lp46Algebra.r1126c19, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update]
    exact ⟨(gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)).mono fun x h => Or.inl h,
      Filter.Eventually.of_forall fun x => square_defined x _⟩
  have hG := ((h env hcs (-1) hF).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).self_of_nhds
  simp [Lp46Algebra.r1126c19Nondeg, Lp46Algebra.r1126c19, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update] at hG
  have hk : ¬∃ k : ℤ, (-1 / 2 + 2 : ℝ) = k := by
    rintro ⟨k, hk⟩
    have h2 : (3 : ℤ) = 2 * k := by exact_mod_cast (by rw [← hk]; norm_num : (3 : ℝ) = 2 * k)
    omega
  exact hG.elim (by norm_num) hk

/-- The same constants over `ℂ`. -/
theorem r1126c19Nondeg_counterexample_holdsF_complex :
    ¬Lp46Algebra.r1126c19Nondeg.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "b" ∨ s = "d" ∨ s = "p" ∨ s = "q" then 0 else
    if s = "g" then -1 else if s = "m" then -1 / 2 else 1
  have hcs : ∀ c ∈ Lp46Algebra.r1126c19Nondeg.conditions, CondF Interp.complex PowerExt.complex env
    c := by
    simp [Lp46Algebra.r1126c19Nondeg, Lp46Algebra.r1126c19, CondF, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp46Algebra.r1126c19Nondeg.body := by
    simp [Lp46Algebra.r1126c19Nondeg, Lp46Algebra.r1126c19, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update]
    exact ⟨(continuous_neg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds
      (by simp))).mono fun x h => Or.inl h, Filter.Eventually.of_forall fun x => square_defined x _⟩
  have hG := ((h env hcs (-1) hF).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).self_of_nhds
  simp [Lp46Algebra.r1126c19Nondeg, Lp46Algebra.r1126c19, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update] at hG
  have hk : ¬∃ k : ℤ, (-1 / 2 + 2 : ℂ) = k := by
    rintro ⟨k, hk⟩
    have h2 : (3 : ℤ) = 2 * k := by exact_mod_cast (by rw [← hk]; norm_num : (3 : ℂ) = 2 * k)
    omega
  exact hG.elim (by simp [Complex.mem_slitPlane_iff]) hk

end OSR.Rubi.Section1_1_2_Even
