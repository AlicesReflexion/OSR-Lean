module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp40Algebra
public import OSR.Handoff.Lp41AlgebraRepairs
public import OSR.Handoff.Lp42AlgebraScale
public import OSR.Handoff.Lp43Algebra
public import OSR.Handoff.Lp45Algebra

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.2.4: `(e x)^m (a + b x^2)^p (c + d x^2)^q`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section1_1_2_4

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] Lp41Algebra.r1124c2 Lp41Algebra.r1124c3 Lp41Algebra.r1124c22
  Lp42Algebra.r1124c11 Lp42AlgebraScale.scaleGuard

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem hasDerivAt_even {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a c t p : 𝕜} (h : P.powDefined (a + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (a + c * v ^ 2) p)
      (p * P.pow (a + c * t ^ 2) p * (c * (2 * t)) / (a + c * t ^ 2)) t := by
  refine K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) h ?_
  simpa using ((hasDerivAt_pow 2 t).const_mul c).const_add a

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
/-- #1: `(a + b x^2)^p (c + d x^2)^p = (a c + b d x^4)^p` when `b c + a d = 0`. -/
private theorem r1124c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" Lp40Algebra.r1124c1.conditions Lp40Algebra.r1124c1.body
      Lp40Algebra.r1124c1.result Lp40Algebra.r1124c1.integrals := by
  intro env hcs t hF
  simp [Lp40Algebra.r1124c1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hrel, ha, hc⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hs (x : 𝕜) : a * c + b * d * x ^ 4 = (a + b * x ^ 2) * (c + d * x ^ 2) := by
    linear_combination -x ^ 2 * hrel
  have hp (x : 𝕜) := product a c b d (x ^ 2) p ha hc (by linear_combination hrel)
  simp only [hs]
  refine ⟨⟨hX, (hA.and hC).mono fun x h => (hp x h.1 h.2).1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hp t hA.self_of_nhds hC.self_of_nhds).2, mul_assoc]

theorem r1124c1_holdsF_real : Lp40Algebra.r1124c1.HoldsF .real :=
  r1124c1_holdsF Interp.real PowerExt.real PowerCalc.real real_product

theorem r1124c1_holdsF_complex : Lp40Algebra.r1124c1.HoldsF .complex :=
  r1124c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_product

/-- #2: an elementary antiderivative for `x^3` when `b c + a d = 0`. -/
private theorem r1124c2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Lp41AlgebraRepairs.r1124c2Nondeg.conditions
      Lp41AlgebraRepairs.r1124c2Nondeg.body
      Lp41AlgebraRepairs.r1124c2Nondeg.result := by
  intro env hcs t hF
  simp [Lp41AlgebraRepairs.r1124c2Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hrel, ⟨hb, hd⟩, hp⟩ := hcs
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  convert ((hasDerivAt_even K hAi.self_of_nhds).mul
    (hasDerivAt_even K hCi.self_of_nhds)).const_mul (4 * b * d * (p + 1))⁻¹ using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0]
  generalize P.pow (a + b * t ^ 2) p = U, P.pow (c + d * t ^ 2) p = W
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-2 * U * W * t) * hrel

theorem r1124c2Nondeg_holdsF_real : Lp41AlgebraRepairs.r1124c2Nondeg.HoldsF .real :=
  r1124c2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1124c2Nondeg_holdsF_complex : Lp41AlgebraRepairs.r1124c2Nondeg.HoldsF .complex :=
  r1124c2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #3: an elementary antiderivative when `b c + a d = 0` and `m + 4 p + 5 = 0`. -/
private theorem r1124c3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Lp41AlgebraRepairs.r1124c3Nondeg.conditions
      Lp41AlgebraRepairs.r1124c3Nondeg.body
      Lp41AlgebraRepairs.r1124c3Nondeg.result := by
  intro env hcs t hF
  simp [Lp41AlgebraRepairs.r1124c3Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hm, ⟨⟨ha, hc⟩, he⟩, hp⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  have ht := right_ne_zero_of_mul hX0
  refine ⟨by tauto, ?_⟩
  convert (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (hasDerivAt_even K hAi.self_of_nhds)).mul
    (hasDerivAt_even K hCi.self_of_nhds)).const_mul (-(4 * a * c * e * (p + 1))⁻¹) using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one p hC0]
  obtain rfl : m = -(4 * p) - 5 := by linear_combination hm
  generalize P.pow (e * t) _ = X, P.pow (a + b * t ^ 2) p = U, P.pow (c + d * t ^ 2) p = W
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-2 * X * U * W * t ^ 2 * (p + 1)) * hrel

theorem r1124c3Nondeg_holdsF_real : Lp41AlgebraRepairs.r1124c3Nondeg.HoldsF .real :=
  r1124c3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1124c3Nondeg_holdsF_complex : Lp41AlgebraRepairs.r1124c3Nondeg.HoldsF .complex :=
  r1124c3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #22: an elementary antiderivative when `a d (m + 1) = b c (m + 2 p + 3)`. -/
private theorem r1124c22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Lp41AlgebraRepairs.r1124c22Nondeg.conditions
      Lp41AlgebraRepairs.r1124c22Nondeg.body
      Lp41AlgebraRepairs.r1124c22Nondeg.result := by
  intro env hcs t hF
  simp [Lp41AlgebraRepairs.r1124c22Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hrel, -, ⟨ha, he⟩, hm1⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have ht := right_ne_zero_of_mul hX0
  refine ⟨by tauto, ?_⟩
  convert ((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (hasDerivAt_even K hAi.self_of_nhds)).const_mul (c * (a * e * (m + 1))⁻¹) using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X, P.pow (a + b * t ^ 2) p = U
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (X * U * t ^ 2) * hrel

theorem r1124c22Nondeg_holdsF_real : Lp41AlgebraRepairs.r1124c22Nondeg.HoldsF .real :=
  r1124c22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1124c22Nondeg_holdsF_complex : Lp41AlgebraRepairs.r1124c22Nondeg.HoldsF .complex :=
  r1124c22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #19: the substitution `u = x^2`. -/
private theorem r1124c19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp42Algebra.r1124c19.conditions Lp42Algebra.r1124c19.body
      Lp42Algebra.r1124c19.result Lp42Algebra.r1124c19.integrals Lp42Algebra.r1124c19.substs := by
  intro env hcs t hF
  simp [Lp42Algebra.r1124c19, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hA, hC⟩ := hF
  refine ⟨⟨K.defined_affine_nhds hA.self_of_nhds, K.defined_affine_nhds hC.self_of_nhds⟩,
    fun Φ h1 => ?_⟩
  have h2 : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert (h1.comp t h2).const_mul 2⁻¹ using 1
  · rfl
  field_simp

theorem r1124c19_holdsF_real : Lp42Algebra.r1124c19.HoldsF .real :=
  r1124c19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1124c19_holdsF_complex : Lp42Algebra.r1124c19.HoldsF .complex :=
  r1124c19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #11: the substitution `u = x^2` for an odd `m`. -/
private theorem r1124c11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp42AlgebraScale.r1124c11Nondeg.conditions
      Lp42AlgebraScale.r1124c11Nondeg.body
      Lp42AlgebraScale.r1124c11Nondeg.result Lp42AlgebraScale.r1124c11Nondeg.integrals
        Lp42AlgebraScale.r1124c11Nondeg.substs := by
  intro env hcs t hF
  simp [Lp42AlgebraScale.r1124c11Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain rfl : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination 2 * hk - (m - 1) * mul_inv_cancel₀ (two_ne_zero (α := 𝕜))
  rw [hk]
  simp only [K.pow_int] at *
  obtain ⟨⟨hX, hB⟩, hC⟩ := hF
  have hB0 := K.ne_zero _ _ hB.self_of_nhds
  have hb := left_ne_zero_of_mul hB0
  have ht : t ≠ 0 := fun h => hB0 (by simp [h])
  have hBk : P.powDefined (0 + b * t ^ 2) (p + k) := by
    simpa using K.shift_defined _ _ k hB.self_of_nhds
  have hBi : ∀ᶠ u in 𝓝 (t ^ 2), P.powDefined (b * u) (p + k) := by
    simpa using K.defined_affine_nhds hBk
  refine ⟨⟨hBi, K.defined_affine_nhds hC.self_of_nhds⟩, fun Φ h1 =>
    ⟨⟨K.int_defined b k hb, Or.inl (zpow_ne_zero k hb)⟩, ?_⟩⟩
  have h2 : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert (h1.comp t h2).const_mul (2 * b ^ k)⁻¹ using 1
  · rfl
  have hbk := zpow_ne_zero k hb
  rw [K.pow_add_int _ _ _ hB0, mul_zpow, zpow_add₀ ht, zpow_mul, zpow_one, zpow_ofNat]
  field_simp

theorem r1124c11Nondeg_holdsF_real : Lp42AlgebraScale.r1124c11Nondeg.HoldsF .real :=
  r1124c11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1124c11Nondeg_holdsF_complex : Lp42AlgebraScale.r1124c11Nondeg.HoldsF .complex :=
  r1124c11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #49: partial fractions, lowering the exponent of `e x`. -/
private theorem r1124c49_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp45Algebra.r1124c49.conditions Lp45Algebra.r1124c49.body
      Lp45Algebra.r1124c49.result Lp45Algebra.r1124c49.integrals := by
  intro env hcs t hF
  simp [Lp45Algebra.r1124c49, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hr, -, -⟩ := hcs
  obtain ⟨hX, hD⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_neg_two hx
  have he := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  have hA := hz.mono fun x h => (Or.inl h.1 : _ ∨ P.powDefined (a + b * x ^ 2) (-1))
  have hC := hz.mono fun x h => (Or.inl h.2 : _ ∨ P.powDefined (c + d * x ^ 2) (-1))
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hr, ?_⟩⟩
  convert (h1.const_mul (-(a * e ^ 2 * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (c * e ^ 2 * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_two m hX0]
  generalize P.pow (e * t) m = X
  generalize hs : b * c + -(a * d) = s at hr ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hs, ← hzA, ← hzC]
  ring

theorem r1124c49_holdsF_real : Lp45Algebra.r1124c49.HoldsF .real :=
  r1124c49_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1124c49_holdsF_complex : Lp45Algebra.r1124c49.HoldsF .complex :=
  r1124c49_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #50: partial fractions. -/
private theorem r1124c50_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp43Algebra.r1124c50.conditions Lp43Algebra.r1124c50.body
      Lp43Algebra.r1124c50.result Lp43Algebra.r1124c50.integrals := by
  intro env hcs t hF
  simp [Lp43Algebra.r1124c50, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hr := hcs
  obtain ⟨hX, hD⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  have hA := hz.mono fun x h => (Or.inl h.1 : _ ∨ P.powDefined (a + b * x ^ 2) (-1))
  have hC := hz.mono fun x h => (Or.inl h.2 : _ ∨ P.powDefined (c + d * x ^ 2) (-1))
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hr, ?_⟩⟩
  convert (h1.const_mul (b * (b * c + -(a * d))⁻¹)).add
    (h2.const_mul (-(d * (b * c + -(a * d))⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize P.pow (e * t) m = X
  generalize hs : b * c + -(a * d) = s at hr ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hs, ← hzA, ← hzC]
  ring

theorem r1124c50_holdsF_real : Lp43Algebra.r1124c50.HoldsF .real :=
  r1124c50_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1124c50_holdsF_complex : Lp43Algebra.r1124c50.HoldsF .complex :=
  r1124c50_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #62: partial fractions, lowering the exponent of `x`. -/
private theorem r1124c62_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp45Algebra.r1124c62.conditions Lp45Algebra.r1124c62.body
      Lp45Algebra.r1124c62.result Lp45Algebra.r1124c62.integrals := by
  intro env hcs t hF
  simp [Lp45Algebra.r1124c62, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hr, -⟩ := hcs
  obtain ⟨hX, hD⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_neg_two hx
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  have hA := hz.mono fun x h => (Or.inl h.1 : _ ∨ P.powDefined (a + b * x ^ 2) (-1))
  have hC := hz.mono fun x h => (Or.inl h.2 : _ ∨ P.powDefined (c + d * x ^ 2) (-1))
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hr, ?_⟩⟩
  convert (h1.const_mul (-(a * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (c * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_two m hX0]
  generalize P.pow (t) m = X
  generalize hs : b * c + -(a * d) = s at hr ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hs, ← hzA, ← hzC]
  ring

theorem r1124c62_holdsF_real : Lp45Algebra.r1124c62.HoldsF .real :=
  r1124c62_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1124c62_holdsF_complex : Lp45Algebra.r1124c62.HoldsF .complex :=
  r1124c62_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end OSR.Rubi.Section1_1_2_4
