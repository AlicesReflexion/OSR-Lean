module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.LogSquare
public import OSR.Handoff.Lp40Algebra
public import OSR.Handoff.ScaleSplit
public import OSR.IntegrationNum1.BinomialProducts

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.3.2: `(c x)^m (a + b x^n)^p`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only, and a
counterexample over `ℂ` to the logarithmic endpoint of #83. -/

namespace OSR.Rubi.Section1_1_3_2

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] ScaleReduction.rubi1132r83Lower ScaleReduction.rubi1132r83Endpoint
  ScaleReduction.Scale.product ScaleReduction.Scale.reduced ScaleReduction.Scale.leading
  ScaleReduction.Scale.coeff ScaleReduction.Scale.weight ScaleReduction.shifted LogSquare.halfLog

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem hasDerivAt_scaled {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a b c n p t : 𝕜} (hn : P.powDefined (c * t) n)
    (hp : P.powDefined (a + b * P.pow (c * t) n) p) :
    HasDerivAt (fun v => P.pow (a + b * P.pow (c * v) n) p) (p * P.pow (a + b * P.pow (c * t) n) p *
      (b * (n * c * P.pow (c * t) n / (c * t))) / (a + b * P.pow (c * t) n)) t :=
  K.hasDerivAt_comp' (f := fun v => a + b * P.pow (c * v) n) hp
    (((K.hasDerivAt_scale hn).const_mul b).const_add a)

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

/-- #4: an elementary antiderivative for `m = 2 n - 1` when `a2 b1 + a1 b2 = 0`. -/
private theorem rubi1132r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1132r4Nondeg.conditions
      IntegrationNum1.rubi1132r4Nondeg.body
      IntegrationNum1.rubi1132r4Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1132r4Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, rfl, -, ⟨⟨hb1, hb2⟩, hn⟩, hp⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have hN0 := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  convert ((K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
      (2 * b1 * b2 * n * (p + 1))⁻¹ using 1
  · funext v; simp only [Pi.mul_apply]; ring
  have hX2 : P.pow t (2 * n + -1) = P.pow t n * P.pow t n / t := by
    have h := (combine t n n 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [K.pow_add_neg_one _ hN0, show 2 * n = n + n * ((1 : ℤ) : 𝕜) by push_cast; ring, h, zpow_one]
  rw [hX2, K.pow_add_one p hA0, K.pow_add_one p hC0]
  generalize P.pow (a1 + b1 * P.pow t n) p = U, P.pow (a2 + b2 * P.pow t n) p = W
  generalize P.pow t n = y at *
  generalize hzA : a1 + b1 * y = Az at hA0 ⊢
  generalize hzC : a2 + b2 * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-y * U * W) * hrel

theorem rubi1132r4Nondeg_holdsF_real : IntegrationNum1.rubi1132r4Nondeg.HoldsF .real :=
  rubi1132r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1132r4Nondeg_holdsF_complex : IntegrationNum1.rubi1132r4Nondeg.HoldsF .complex :=
  rubi1132r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

/-- #7: an elementary antiderivative for `m + 1 = -2 n (p + 1)` when `a2 b1 + a1 b2 = 0`. -/
private theorem rubi1132r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1132r7Nondeg.conditions
      IntegrationNum1.rubi1132r7Nondeg.body
      IntegrationNum1.rubi1132r7Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1132r7Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, ⟨hn, hm⟩, -, ⟨⟨ha1, ha2⟩, hc⟩, hm1⟩ := hcs
  have hn2 := hn.elim (mul_ne_zero (two_ne_zero (α := 𝕜))) (K.ne_zero _ _)
  have hm' : m + 1 = -(2 * n * (p + 1)) := by
    linear_combination 2 * n * hm - (m + 1) * mul_inv_cancel₀ hn2
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hN0 := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  convert ((K.hasDerivAt_scale hXi.self_of_nhds).mul
    ((K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds))).const_mul (a1 * a2 * c * (m + 1))⁻¹
      using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one p hC0]
  generalize P.pow (c * t) m = X
  rw [hm'] at hm1 ⊢
  have hn0 := right_ne_zero_of_mul hn2
  have hp1 : p + 1 ≠ 0 := fun h => hm1 (by simp [h])
  generalize P.pow (a1 + b1 * P.pow t n) p = U, P.pow (a2 + b2 * P.pow t n) p = W
  generalize P.pow t n = y at *
  generalize hzA : a1 + b1 * y = Az at hA0 ⊢
  generalize hzC : a2 + b2 * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-X * U * W * y) * hrel

theorem rubi1132r7Nondeg_holdsF_real : IntegrationNum1.rubi1132r7Nondeg.HoldsF .real :=
  rubi1132r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1132r7Nondeg_holdsF_complex : IntegrationNum1.rubi1132r7Nondeg.HoldsF .complex :=
  rubi1132r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #83: lowering the exponent `p`. -/
private theorem rubi1132r83Lower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" ScaleReduction.rubi1132r83Lower.conditions
      ScaleReduction.rubi1132r83Lower.body
      ScaleReduction.rubi1132r83Lower.result ScaleReduction.rubi1132r83Lower.integrals := by
  intro env hcs t hF
  simp [ScaleReduction.rubi1132r83Lower, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hs⟩ := hcs
  obtain ⟨hX, hN, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hN0 := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hd := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hc := left_ne_zero_of_mul hN0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((hasDerivAt_id' t).mul ((K.hasDerivAt_scale hX.self_of_nhds).mul
    (hasDerivAt_scaled K hN.self_of_nhds hA.self_of_nhds))).const_mul (m + 1 + n * p)⁻¹).add
    (h1.const_mul (a * (n * p) * (m + 1 + n * p)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (d * t) m = X, P.pow (a + b * P.pow (c * t) n) p = U
  generalize P.pow (c * t) n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzs : m + 1 + n * p = s at hs ⊢
  field_simp
  rw [← hzs, ← hzA]
  ring

theorem rubi1132r83Lower_holdsF_real : ScaleReduction.rubi1132r83Lower.HoldsF .real :=
  rubi1132r83Lower_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1132r83Lower_holdsF_complex : ScaleReduction.rubi1132r83Lower.HoldsF .complex :=
  rubi1132r83Lower_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #83 at `p = 0`. -/
private theorem rubi1132r83Endpoint_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" ScaleReduction.rubi1132r83Endpoint.conditions
      ScaleReduction.rubi1132r83Endpoint.body
      ScaleReduction.rubi1132r83Endpoint.result := by
  intro env hcs t hF
  simp [ScaleReduction.rubi1132r83Endpoint, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, hm⟩ := hcs
  have e0 (x : 𝕜) : P.pow x 0 = 1 := by simpa using K.pow_int x 0
  simp only [e0, mul_one] at *
  obtain ⟨hX, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have ht := right_ne_zero_of_mul hX0
  have hd := left_ne_zero_of_mul hX0
  refine ⟨by tauto, ?_⟩
  convert ((hasDerivAt_id' t).mul (K.hasDerivAt_scale hX.self_of_nhds)).const_mul (m + 1)⁻¹ using 1
  · funext v; simp only [Pi.mul_apply]; ring
  generalize P.pow (d * t) m = X
  field_simp
  ring

theorem rubi1132r83Endpoint_holdsF_real : ScaleReduction.rubi1132r83Endpoint.HoldsF .real :=
  rubi1132r83Endpoint_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1132r83Endpoint_holdsF_complex : ScaleReduction.rubi1132r83Endpoint.HoldsF .complex :=
  rubi1132r83Endpoint_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #83 with `c = d`: one factor `a + b (c x)^n` is distributed. -/
private theorem rubi1132r83Split_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" ScaleReduction.rubi1132r83Split.conditions
      ScaleReduction.rubi1132r83Split.body
      ScaleReduction.rubi1132r83Split.result ScaleReduction.rubi1132r83Split.integrals := by
  intro env hcs t hF
  simp [ScaleReduction.rubi1132r83Split, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  obtain ⟨-, rfl⟩ := hcs
  obtain ⟨hX, hN, hA⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hs (x : 𝕜) (h₁ : P.powDefined (c * x) m) (h₂ : P.powDefined (c * x) n) := by
    simpa using combine _ m n 1 h₁ h₂
  have hXn := (hX.and hN).mono fun x h => (hs x h.1 h.2).1
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul a).add (h2.const_mul b) using 1
  rw [(hs t hX.self_of_nhds hN.self_of_nhds).2, K.pow_add_neg_one p hA0]
  generalize P.pow (a + b * P.pow (c * t) n) p = U
  generalize P.pow (c * t) n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]

theorem rubi1132r83Split_holdsF_real : ScaleReduction.rubi1132r83Split.HoldsF .real :=
  rubi1132r83Split_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1132r83Split_holdsF_complex : ScaleReduction.rubi1132r83Split.HoldsF .complex :=
  rubi1132r83Split_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- Release #1: `(a1 + b1 x^n)^p (a2 + b2 x^n)^p = (a1 a2 + b1 b2 x^(2 n))^p` when
`a2 b1 + a1 b2 = 0`. -/
private theorem r1132c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (_ : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" Lp40Algebra.r1132c1.conditions Lp40Algebra.r1132c1.body
      Lp40Algebra.r1132c1.result Lp40Algebra.r1132c1.integrals := by
  intro env hcs t hF
  simp [Lp40Algebra.r1132c1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2 at *
  obtain ⟨hrel, h1, h2⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have h2n (x : 𝕜) (h : P.powDefined x n) :
      P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n * P.pow x n := by
    have := combine x n n 1 h h
    rwa [zpow_one, show n + n * ((1 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at this
  have hs (x : 𝕜) (h : P.powDefined x n) : a1 * a2 + b1 * b2 * P.pow x (2 * n) =
      (a1 + b1 * P.pow x n) * (a2 + b2 * P.pow x n) := by
    rw [(h2n x h).2]
    linear_combination -P.pow x n * hrel
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x n) p h1 h2 hrel
  refine ⟨⟨hX, hN.mono fun x h => (h2n x h).1, (hN.and (hA.and hC)).mono fun x h =>
    (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1⟩, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hN.self_of_nhds, (hp t hA.self_of_nhds hC.self_of_nhds).2, mul_assoc]

theorem r1132c1_holdsF_real : Lp40Algebra.r1132c1.HoldsF .real :=
  r1132c1_holdsF Interp.real PowerExt.real PowerCalc.real real_combine real_product

theorem r1132c1_holdsF_complex : Lp40Algebra.r1132c1.HoldsF .complex :=
  r1132c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine complex_product

/-- #83 at `p = 0`, `m = -1`: the logarithm of `x^2`, which is defined on both half-lines. -/
theorem rubi1132r83Log_holdsF_real : LogSquare.rubi1132r83Log.HoldsF .real := by
  intro env hcs t hF
  simp [LogSquare.rubi1132r83Log, CondF, DefinedF, evalF] at hcs hF ⊢
  obtain ⟨hp, hm⟩ := hcs
  rw [hp, hm] at hF
  obtain ⟨hX, -⟩ := hF
  have h0 := PowerCalc.real.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul h0
  have ht := right_ne_zero_of_mul h0
  have e0 (x : ℝ) : PowerExt.real.pow x 0 = 1 := by simpa using PowerCalc.real.pow_int x 0
  rw [hp, hm]
  simp only [e0, PowerCalc.real.pow_neg_one]
  refine ⟨⟨(eventually_ne_nhds ht).mono fun x hx => mul_self_pos.2 hx, Or.inl hd⟩, ?_⟩
  convert (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).log
    (mul_self_ne_zero.2 ht)).const_mul (2⁻¹ * (env "d")⁻¹) using 1
  · funext v; simp only [Interp.real, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- Over `ℂ` the antiderivative jumps where `x^2` crosses the cut of the logarithm, for example at
`x = i`. -/
theorem rubi1132r83Log_counterexample_holdsF_complex :
    ¬LogSquare.rubi1132r83Log.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "m" then -1 else if s = "p" ∨ s = "n" then 0 else 1
  have hcs : ∀ c ∈ LogSquare.rubi1132r83Log.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [LogSquare.rubi1132r83Log, CondF, DefinedF, evalF, env]
  have hF : ∀ᶠ v in 𝓝 Complex.I, DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) LogSquare.rubi1132r83Log.body := by
    simp [LogSquare.rubi1132r83Log, DefinedF, evalF, env, PowerExt.complex, Interp.complex]
    have hne : ∀ᶠ x in 𝓝 Complex.I, x ≠ 0 := eventually_ne_nhds Complex.I_ne_zero
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, -1, by simp⟩, hne.mono fun x hx =>
      Or.inr ⟨hx, 0, by simp⟩, Or.inr ⟨0, by simp⟩⟩
  have hG := (h env hcs Complex.I hF).2
  simp [LogSquare.rubi1132r83Log, evalF, env, PowerExt.complex, Interp.complex] at hG
  exact LogSquare.cut (by simpa [Complex.cpow_neg_one] using hG.continuousAt)

end OSR.Rubi.Section1_1_3_2
