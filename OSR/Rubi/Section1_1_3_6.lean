module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp50Algebra
public import OSR.IntegrationNum1.BinomialProducts

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.3.6: `(g x)^m (a + b x^n)^p (c + d x^n)^q (e + f x^n)^r`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section1_1_3_6

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
private theorem scale_int {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {e x m n : 𝕜} {k : ℤ}
    (he : e ≠ 0) (hn : n = k) (hx : P.powDefined x n) (hm : P.powDefined (e * x) m) :
    P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
      P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n) := by
  subst hn
  rw [K.pow_add_int _ _ _ (mul_ne_zero he (K.ne_zero _ _ hx)), K.pow_int, K.pow_int, mul_zpow]
  exact ⟨K.int_defined _ _ he, zpow_ne_zero _ he, K.shift_defined _ _ _ hm, rfl⟩

omit [CharZero 𝕜] in
private theorem lower_int {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {e x m n : 𝕜} {k : ℤ}
    (he : e ≠ 0) (hn : n = k) (hx : P.powDefined x n) (hm : P.powDefined (e * x) m) :
    P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.pow x n ≠ 0 ∧ P.powDefined (e * x) (m + -n) ∧
      P.pow (e * x) (m + -n) = P.pow (e * x) m * (P.pow e n * P.pow x n)⁻¹ := by
  subst hn
  have hx0 := K.ne_zero _ _ hx
  rw [← Int.cast_neg, K.pow_add_int _ _ _ (mul_ne_zero he hx0), K.pow_int, K.pow_int, zpow_neg,
    mul_zpow]
  exact ⟨K.int_defined _ _ he, zpow_ne_zero _ he, zpow_ne_zero _ hx0, K.shift_defined _ _ _ hm, rfl⟩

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

omit [CharZero 𝕜] in
/-- #11: raising the exponent of `a + b x^n` for a positive integer `n`. -/
private theorem rubi1136r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1136r11Nondeg.conditions
      IntegrationNum1.rubi1136r11Nondeg.body
      IntegrationNum1.rubi1136r11Nondeg.result IntegrationNum1.rubi1136r11Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1136r11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨⟨⟨ha, -⟩, hn⟩, hr⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (-((b * e + -(a * f)) * (a * g * n * (b * c + -(a * d)) * (p + 1))⁻¹))).add
    (h1.const_mul ((a * n * (b * c + -(a * d)) * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rubi1136r11Nondeg_holdsF_real : IntegrationNum1.rubi1136r11Nondeg.HoldsF .real :=
  rubi1136r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1136r11Nondeg_holdsF_complex : IntegrationNum1.rubi1136r11Nondeg.HoldsF .complex :=
  rubi1136r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #25: raising the exponent of `a + b x^n`. -/
private theorem rubi1136r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1136r25Nondeg.conditions
      IntegrationNum1.rubi1136r25Nondeg.body
      IntegrationNum1.rubi1136r25Nondeg.result IntegrationNum1.rubi1136r25Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1136r25Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨⟨⟨ha, -⟩, hn⟩, hr⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (-((b * e + -(a * f)) * (a * g * n * (b * c + -(a * d)) * (p + 1))⁻¹))).add
    (h1.const_mul ((a * n * (b * c + -(a * d)) * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rubi1136r25Nondeg_holdsF_real : IntegrationNum1.rubi1136r25Nondeg.HoldsF .real :=
  rubi1136r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1136r25Nondeg_holdsF_complex : IntegrationNum1.rubi1136r25Nondeg.HoldsF .complex :=
  rubi1136r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #10: raising the exponent of `a + b x^n` and lowering that of `g x` for a positive integer `n`.
  -/
private theorem rubi1136r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1136r10Nondeg.conditions
      IntegrationNum1.rubi1136r10Nondeg.body
      IntegrationNum1.rubi1136r10Nondeg.result IntegrationNum1.rubi1136r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1136r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, -, ⟨⟨hb, hn⟩, hr⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := lower_int (x := x) (m := m) K hg ((I.toInt?_eq _ _).1 hk)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.2.1
  have hMi := hM.mono fun x hx => K.defined_add_one hx
  obtain ⟨hgn, hgn0, hy0, -, hlow⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  have hgi := K.defined_add_neg_one hgn
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hMi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (P.pow g (n + -1) * (b * e + -(a * f)) * (b * n * (b * c + -(a * d)) * (p + 1))⁻¹)).add
    (h1.const_mul (-(P.pow g n * (b * n * (b * c + -(a * d)) * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one (m + -n) hX0, hlow, K.pow_add_neg_one n hg, K.pow_add_one p hA0, K.pow_add_one
    q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rubi1136r10Nondeg_holdsF_real : IntegrationNum1.rubi1136r10Nondeg.HoldsF .real :=
  rubi1136r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1136r10Nondeg_holdsF_complex : IntegrationNum1.rubi1136r10Nondeg.HoldsF .complex :=
  rubi1136r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #14: lowering the exponent of `g x` for a positive integer `n`. -/
private theorem rubi1136r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1136r14Nondeg.conditions
      IntegrationNum1.rubi1136r14Nondeg.body
      IntegrationNum1.rubi1136r14Nondeg.result IntegrationNum1.rubi1136r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1136r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, ⟨hb, hd⟩, hs0⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := lower_int (x := x) (m := m) K hg ((I.toInt?_eq _ _).1 hk)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.2.1
  have hMi := hM.mono fun x hx => K.defined_add_one hx
  obtain ⟨hgn, hgn0, hy0, -, hlow⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  have hgi := K.defined_add_neg_one hgn
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hMi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (f * P.pow g (n + -1) * (b * d * (m + n * (p + q + 1) + 1))⁻¹)).add
    (h1.const_mul (-(P.pow g n * (b * d * (m + n * (p + q + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one (m + -n) hX0, hlow, K.pow_add_neg_one n hg, K.pow_add_one p hA0, K.pow_add_one
    q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize hs' : m + n * (p + q + 1) + 1 = s at hs0 ⊢
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs']
  ring

theorem rubi1136r14Nondeg_holdsF_real : IntegrationNum1.rubi1136r14Nondeg.HoldsF .real :=
  rubi1136r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1136r14Nondeg_holdsF_complex : IntegrationNum1.rubi1136r14Nondeg.HoldsF .complex :=
  rubi1136r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #15: raising the exponent of `g x` for a positive integer `n`. -/
private theorem rubi1136r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1136r15Nondeg.conditions
      IntegrationNum1.rubi1136r15Nondeg.body
      IntegrationNum1.rubi1136r15Nondeg.result IntegrationNum1.rubi1136r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1136r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, ⟨⟨ha, hc⟩, -⟩, hm⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := scale_int (x := x) (m := m) K hg ((I.toInt?_eq _ _).1 hk)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.1
  obtain ⟨hgn, hgn0, -, hup⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (e * (a * c * g * (m + 1))⁻¹)).add (h1.const_mul ((a * c * P.pow g n * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hup, K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi1136r15Nondeg_holdsF_real : IntegrationNum1.rubi1136r15Nondeg.HoldsF .real :=
  rubi1136r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1136r15Nondeg_holdsF_complex : IntegrationNum1.rubi1136r15Nondeg.HoldsF .complex :=
  rubi1136r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #5: the substitution `u = x^n` for `m = n - 1`. -/
private theorem rubi1136r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi1136r5Nondeg.conditions
      IntegrationNum1.rubi1136r5Nondeg.body
      IntegrationNum1.rubi1136r5Nondeg.result IntegrationNum1.rubi1136r5Nondeg.integrals
        IntegrationNum1.rubi1136r5Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1136r5Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hm, hn0⟩ := hcs
  obtain rfl : m = n + -1 := by linear_combination hm
  obtain ⟨⟨⟨-, hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  refine ⟨⟨hN, ⟨K.defined_affine_nhds hA.self_of_nhds, K.defined_affine_nhds hC.self_of_nhds⟩,
    K.defined_affine_nhds hE.self_of_nhds⟩,
    fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert (hΦ.comp t (K.hasDerivAt_var hN.self_of_nhds)).const_mul n⁻¹ using 1
  · rfl
  rw [K.pow_add_neg_one n ht]
  field_simp

theorem rubi1136r5Nondeg_holdsF_real : IntegrationNum1.rubi1136r5Nondeg.HoldsF .real :=
  rubi1136r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1136r5Nondeg_holdsF_complex : IntegrationNum1.rubi1136r5Nondeg.HoldsF .complex :=
  rubi1136r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #39: `(e1 + f1 x^(n / 2))^r (e2 + f2 x^(n / 2))^r = (e1 e2 + f1 f2 x^n)^r` when
`e2 f1 + e1 f2 = 0`. -/
private theorem r1136c39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" Lp50Algebra.r1136c39.conditions Lp50Algebra.r1136c39.body
      Lp50Algebra.r1136c39.result Lp50Algebra.r1136c39.integrals := by
  intro env hcs t hF
  simp [Lp50Algebra.r1136c39, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e1" = e1, env "e2" = e2, env
    "f1" = f1, env "f2" = f2, env "g" = g, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p,
    env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h, o1, o2⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨hXAC, hN, hD⟩, -, hE⟩ := hF
  have factor (x : 𝕜) (hx : P.powDefined x N) : e1 * e2 + f1 * f2 * P.pow x (2 * N) =
      (e1 + f1 * P.pow x N) * (e2 + f2 * P.pow x N) := by
    have h' := (combine x N N 1 hx hx).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h'
    rw [h', zpow_one]
    linear_combination -P.pow x N * h
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (e1 * e2 + f1 * f2 * P.pow x (2 * N)) r := by
    filter_upwards [hN, hD, hE] with x h₁ h₂ h₃
    exact factor x h₁ ▸ (product _ _ _ _ _ _ o1 o2 h h₂ h₃).1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [factor t hN.self_of_nhds,
    (product _ _ _ _ _ _ o1 o2 h hD.self_of_nhds hE.self_of_nhds).2]
  ring

theorem r1136c39_holdsF_real : Lp50Algebra.r1136c39.HoldsF .real :=
  r1136c39_holdsF Interp.real PowerExt.real PowerCalc.real real_combine real_product

theorem r1136c39_holdsF_complex : Lp50Algebra.r1136c39.HoldsF .complex :=
  r1136c39_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine complex_product

end OSR.Rubi.Section1_1_3_6
