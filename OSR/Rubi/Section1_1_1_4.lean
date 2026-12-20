module

public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.BinomialProducts
public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.IntegrationRec120
public import OSR.IntegrationRec13
public import OSR.IntegrationRec170
public import OSR.IntegrationRec193
public import OSR.IntegrationRec40
public import OSR.IntegrationRec42
public import OSR.IntegrationRec5

@[expose] public section

/-! # RUBI 4.16.1 §1.1.1.4 and 1.2.1.4: products of powers of linear factors and of a quadratic

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. Rubi
  4.16.1 numbers. -/

namespace OSR.Rubi.Section1_1_1_4

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec5.rubi1114r3 IntegrationRec120.rubi1114r16
  IntegrationRec170.rubi1114r10 IntegrationRec170.rubi1114r12 IntegrationRec170.rubi1114r8
  IntegrationRec193.rubi1114r4 IntegrationRec13.rubi1214r1 IntegrationRec13.rubi1214r65
  IntegrationRec13.rubi1214r66 IntegrationRec193.rubi1214r4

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

omit [CharZero 𝕜] in
/-- A quadratic base `a + b v + c v^2`. -/
private theorem hasDerivAt_quadratic {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a b c t p : 𝕜} (h : P.powDefined (a + b * t + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (a + b * v + c * v ^ 2) p)
      (p * P.pow (a + b * t + c * t ^ 2) p * (b + c * (2 * t)) / (a + b * t + c * t ^ 2)) t := by
  refine K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) h ?_
  exact ((((hasDerivAt_id' t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv (by simp)

omit [CharZero 𝕜] in
/-- 1.1.1.4 #16: `(g + h x) / ((a + b x) (c + d x))` in partial fractions. -/
private theorem rubi1114r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1114r16Nondeg.conditions
      IntegrationNum1.rubi1114r16Nondeg.body
      IntegrationNum1.rubi1114r16Nondeg.result IntegrationNum1.rubi1114r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1114r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hE, hD⟩ := hF
  have hAC (x : 𝕜) (h : (a + b * x ≠ 0 ∧ c + d * x ≠ 0) ∨
      P.powDefined ((a + b * x) * (c + d * x)) (-1)) : a + b * x ≠ 0 ∧ c + d * x ≠ 0 :=
    h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hAC t hD.self_of_nhds
  refine ⟨⟨⟨hE, hD.mono fun x h => Or.inl (hAC x h).1⟩, hE, hD.mono fun x h =>
    Or.inl (hAC x h).2⟩, fun Φ h1 h2 => ⟨Or.inl hcs, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize hs : b * c + -(a * d) = s at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hs hz hw
  ring

theorem rubi1114r16Nondeg_holdsF_real : IntegrationNum1.rubi1114r16Nondeg.HoldsF .real :=
  rubi1114r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1114r16Nondeg_holdsF_complex : IntegrationNum1.rubi1114r16Nondeg.HoldsF .complex :=
  rubi1114r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #10: raising the exponent of `a + b x`. -/
private theorem rubi1114r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1114r10Nondeg.conditions
      IntegrationNum1.rubi1114r10Nondeg.body
      IntegrationNum1.rubi1114r10Nondeg.result IntegrationNum1.rubi1114r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1114r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hm, hs0⟩, hr0⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have hEi := hE.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hAi, hC⟩, hE⟩, fun Φ h1 => ⟨⟨⟨⟨hAi, hCi⟩, hEi⟩, Or.inl ⟨⟨hm, hs0⟩, hr0⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine hAi.self_of_nhds).const_mul _).mul
    (K.hasDerivAt_affine hCi.self_of_nhds)).mul (K.hasDerivAt_affine hEi.self_of_nhds)).mul_const
      _).add
    (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hA0, K.pow_add_one n hC0, K.pow_add_one p hE0]
  generalize P.pow (a + b * t) m = U
  generalize P.pow (c + d * t) n = V
  generalize P.pow (e + f * t) p = W
  generalize hs : b * c + -(a * d) = s at *
  generalize hr : b * e + -(a * f) = r at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  generalize hy : e + f * t = y at hE0 ⊢
  field_simp
  subst hs hr hz hw hy
  ring

theorem rubi1114r10Nondeg_holdsF_real : IntegrationNum1.rubi1114r10Nondeg.HoldsF .real :=
  rubi1114r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1114r10Nondeg_holdsF_complex : IntegrationNum1.rubi1114r10Nondeg.HoldsF .complex :=
  rubi1114r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #12: lowering the exponent of `a + b x`. -/
private theorem rubi1114r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1114r12Nondeg.conditions
      IntegrationNum1.rubi1114r12Nondeg.body
      IntegrationNum1.rubi1114r12Nondeg.result IntegrationNum1.rubi1114r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1114r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨hd, hf⟩, hs0⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x h => K.defined_add_one h
  have hEi := hE.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hA.mono fun x h => K.defined_add_neg_one h, hC⟩, hE⟩,
    fun Φ h1 => ⟨⟨⟨⟨hA, hCi⟩, hEi⟩, Or.inl ⟨⟨hd, hf⟩, hs0⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine hA.self_of_nhds).const_mul _).mul
    (K.hasDerivAt_affine hCi.self_of_nhds)).mul (K.hasDerivAt_affine hEi.self_of_nhds)).mul_const
      _).add
    (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one m hA0, K.pow_add_one n hC0, K.pow_add_one p hE0]
  generalize P.pow (a + b * t) m = U
  generalize P.pow (c + d * t) n = V
  generalize P.pow (e + f * t) p = W
  generalize hs : m + n + p + 2 = s at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  generalize hy : e + f * t = y at hE0 ⊢
  field_simp
  subst hs hz hw hy
  ring

theorem rubi1114r12Nondeg_holdsF_real : IntegrationNum1.rubi1114r12Nondeg.HoldsF .real :=
  rubi1114r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1114r12Nondeg_holdsF_complex : IntegrationNum1.rubi1114r12Nondeg.HoldsF .complex :=
  rubi1114r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #8: raising the exponent of `a + b x` and lowering that of `c + d x`. -/
private theorem rubi1114r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1114r8Nondeg.conditions
      IntegrationNum1.rubi1114r8Nondeg.body
      IntegrationNum1.rubi1114r8Nondeg.result IntegrationNum1.rubi1114r8Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1114r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨hb, hr0⟩, hm⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hEi := hE.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hAi, hC.mono fun x h => K.defined_add_neg_one h⟩, hE⟩,
    fun Φ h1 => ⟨⟨⟨⟨hAi, hC⟩, hEi⟩, Or.inl ⟨⟨hb, hr0⟩, hm⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine hAi.self_of_nhds).const_mul _).mul
    (K.hasDerivAt_affine hC.self_of_nhds)).mul (K.hasDerivAt_affine hEi.self_of_nhds)).mul_const
      _).add
    (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hA0, K.pow_add_neg_one n hC0, K.pow_add_one p hE0]
  generalize P.pow (a + b * t) m = U
  generalize P.pow (c + d * t) n = V
  generalize P.pow (e + f * t) p = W
  generalize hr : b * e + -(a * f) = r at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  generalize hy : e + f * t = y at hE0 ⊢
  field_simp
  subst hr hz hw hy
  ring

theorem rubi1114r8Nondeg_holdsF_real : IntegrationNum1.rubi1114r8Nondeg.HoldsF .real :=
  rubi1114r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1114r8Nondeg_holdsF_complex : IntegrationNum1.rubi1114r8Nondeg.HoldsF .complex :=
  rubi1114r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #3: raising the exponents of `a + b x` and `c + d x`. -/
private theorem rubi1114r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1114r3Nondeg.conditions
      IntegrationNum1.rubi1114r3Nondeg.body
      IntegrationNum1.rubi1114r3Nondeg.result IntegrationNum1.rubi1114r3Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1114r3Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hk⟩ := hcs
  obtain ⟨⟨⟨⟨hb, hd⟩, hs0⟩, hm⟩, hn⟩ := id hk
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨hAi, hCi⟩, fun Φ h1 => ⟨⟨⟨⟨Or.inl hk, hAi⟩, hCi⟩, Or.inl hk⟩, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).mul_const _).mul
    (K.hasDerivAt_affine hAi.self_of_nhds)).mul (K.hasDerivAt_affine hCi.self_of_nhds)).add
      (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hA0, K.pow_add_one n hC0]
  generalize P.pow (a + b * t) m = U
  generalize P.pow (c + d * t) n = V
  have hs1 : b * c + -(a * d) ≠ 0 := fun h => hs0 (by rw [h]; ring)
  generalize hs : b * c + -(a * d) = s at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hs hz hw
  ring

theorem rubi1114r3Nondeg_holdsF_real : IntegrationNum1.rubi1114r3Nondeg.HoldsF .real :=
  rubi1114r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1114r3Nondeg_holdsF_complex : IntegrationNum1.rubi1114r3Nondeg.HoldsF .complex :=
  rubi1114r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #4: raising the exponent of `a + b x` by two. -/
private theorem rubi1114r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1114r4Nondeg.conditions
      IntegrationNum1.rubi1114r4Nondeg.body
      IntegrationNum1.rubi1114r4Nondeg.result IntegrationNum1.rubi1114r4Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1114r4Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hk⟩ := hcs
  obtain ⟨⟨⟨hb, hs0⟩, hm⟩, hn⟩ := id hk
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨hA.mono fun x h => K.defined_add_two h, hC⟩,
    fun Φ h1 => ⟨⟨⟨⟨Or.inl hk, hAi⟩, hCi⟩, Or.inl hb, Or.inl hk⟩, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).mul_const _).mul
    (K.hasDerivAt_affine hAi.self_of_nhds)).mul (K.hasDerivAt_affine hCi.self_of_nhds)).add
      (h1.const_mul _)).congr_deriv ?_
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [Pi.mul_apply, e3]
  rw [K.pow_add_one m hA0, K.pow_add_two m hA0, K.pow_add_one n hC0]
  generalize P.pow (a + b * t) m = U
  generalize P.pow (c + d * t) n = V
  have hb1 : b ≠ 0 := fun h => hb (by rw [h]; ring)
  have hs1 : b * c + -(a * d) ≠ 0 := fun h => hs0 (by rw [h]; ring)
  generalize hs : b * c + -(a * d) = s at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hs hz hw
  ring

theorem rubi1114r4Nondeg_holdsF_real : IntegrationNum1.rubi1114r4Nondeg.HoldsF .real :=
  rubi1114r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1114r4Nondeg_holdsF_complex : IntegrationNum1.rubi1114r4Nondeg.HoldsF .complex :=
  rubi1114r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #1: the integral of `x^m (f + g x)^n (b x + c x^2)` has one term. -/
private theorem rubi1214r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec40.rubi1214r1Nondeg.conditions
      IntegrationRec40.rubi1214r1Nondeg.body
      IntegrationRec40.rubi1214r1Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec40.rubi1214r1Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, -, hg, hs0⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hXi := hX.mono fun x h => K.defined_add_two h
  refine ⟨⟨⟨hXi, hAi⟩, Or.inl ⟨hg, hs0⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_var hXi.self_of_nhds).const_mul c).mul
    (K.hasDerivAt_affine hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_two m hX0, K.pow_add_one n hA0]
  have key : c * t * ((m + 2) * (f + g * t) + (n + 1) * g * t) =
      g * (m + n + 3) * (b * t + c * t ^ 2) := by
    linear_combination t * h1
  generalize P.pow t m = X
  generalize P.pow (f + g * t) n = U
  trans X * U * (c * t * ((m + 2) * (f + g * t) + (n + 1) * g * t)) / (g * (m + n + 3))
  · generalize f + g * t = z at hA0 ⊢
    generalize m + n + 3 = s at hs0 ⊢
    field_simp
  · rw [key]
    generalize m + n + 3 = s at hs0 ⊢
    field_simp

theorem rubi1214r1Nondeg_holdsF_real : IntegrationRec40.rubi1214r1Nondeg.HoldsF .real :=
  rubi1214r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r1Nondeg_holdsF_complex : IntegrationRec40.rubi1214r1Nondeg.HoldsF .complex :=
  rubi1214r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #65: the integral of `x^2 (d + e x)^m (a + b x + c x^2)^p` has one term. -/
private theorem rubi1214r65Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec42.rubi1214r65Nondeg.conditions
      IntegrationRec42.rubi1214r65Nondeg.body
      IntegrationRec42.rubi1214r65Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec42.rubi1214r65Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, -, ⟨hc, he⟩, hs0⟩ := hcs
  obtain ⟨hL, hA⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hLi, hAi⟩, Or.inl ⟨⟨hc, he⟩, hs0⟩⟩, ?_⟩
  refine (((K.hasDerivAt_affine hLi.self_of_nhds).mul
    (hasDerivAt_quadratic K hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one m hL0, K.pow_add_one p hA0]
  have key : (m + 1) * e * (a + b * t + c * t ^ 2) + (p + 1) * (b + c * (2 * t)) * (d + e * t) =
      c * e * (m + 2 * p + 3) * t ^ 2 := by
    linear_combination h2 + t * h1
  generalize P.pow (d + e * t) m = X
  generalize P.pow (a + b * t + c * t ^ 2) p = U
  trans X * U * ((m + 1) * e * (a + b * t + c * t ^ 2) + (p + 1) * (b + c * (2 * t)) * (d + e * t))
    /
      (c * e * (m + 2 * p + 3))
  · generalize a + b * t + c * t ^ 2 = z at hA0 ⊢
    generalize d + e * t = w at hL0 ⊢
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp
  · rw [key]
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp

theorem rubi1214r65Nondeg_holdsF_real : IntegrationRec42.rubi1214r65Nondeg.HoldsF .real :=
  rubi1214r65Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r65Nondeg_holdsF_complex : IntegrationRec42.rubi1214r65Nondeg.HoldsF .complex :=
  rubi1214r65Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #66: the same for `a + c x^2`. -/
private theorem rubi1214r66Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec42.rubi1214r66Nondeg.conditions
      IntegrationRec42.rubi1214r66Nondeg.body
      IntegrationRec42.rubi1214r66Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec42.rubi1214r66Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, -, ⟨hc, he⟩, hs0⟩ := hcs
  obtain ⟨hL, hA⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hLi, hAi⟩, Or.inl ⟨⟨hc, he⟩, hs0⟩⟩, ?_⟩
  refine (((K.hasDerivAt_affine hLi.self_of_nhds).mul
    (hasDerivAt_even K hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one m hL0, K.pow_add_one p hA0]
  have key : (m + 1) * e * (a + c * t ^ 2) + (p + 1) * (c * (2 * t)) * (d + e * t) =
      c * e * (m + 2 * p + 3) * t ^ 2 := by
    linear_combination e * mul_eq_zero.2 h2 + 2 * c * t * mul_eq_zero.2 h1
  generalize P.pow (d + e * t) m = X
  generalize P.pow (a + c * t ^ 2) p = U
  trans X * U * ((m + 1) * e * (a + c * t ^ 2) + (p + 1) * (c * (2 * t)) * (d + e * t)) /
      (c * e * (m + 2 * p + 3))
  · generalize a + c * t ^ 2 = z at hA0 ⊢
    generalize d + e * t = w at hL0 ⊢
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp
  · rw [key]
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp

theorem rubi1214r66Nondeg_holdsF_real : IntegrationRec42.rubi1214r66Nondeg.HoldsF .real :=
  rubi1214r66Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r66Nondeg_holdsF_complex : IntegrationRec42.rubi1214r66Nondeg.HoldsF .complex :=
  rubi1214r66Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #4: `a + c x^2 = (d + e x) (a / d + c x / e)` when `c d^2 + a e^2 = 0`. -/
private theorem rubi1214r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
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
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1214r4Nondeg.conditions
      IntegrationNum1.rubi1214r4Nondeg.body
      IntegrationNum1.rubi1214r4Nondeg.result IntegrationNum1.rubi1214r4Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1214r4Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hrel, h1, h2, -, hd, he⟩ := hcs
  obtain ⟨⟨hD, hM⟩, hA⟩ := hF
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
  have eA (x : 𝕜) : a + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hrel
  have hs (x : 𝕜) (h₁ : P.powDefined (d + e * x) m) (h₂ : P.powDefined (d + e * x) p) := by
    simpa using combine _ m p 1 h₁ h₂
  have hA' := hA.mono fun x h => split x (eA x ▸ h)
  refine ⟨⟨⟨(hD.and hA').mono fun x h => (hs x h.1 h.2.1).1, hM⟩, ⟨Or.inl hd, Or.inl he⟩,
    hA'.mono fun x h => h.2.1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hs t hD.self_of_nhds hA'.self_of_nhds.1).2, eA t, hA'.self_of_nhds.2.2]
  ring

theorem rubi1214r4Nondeg_holdsF_real : IntegrationNum1.rubi1214r4Nondeg.HoldsF .real :=
  rubi1214r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    real_combine real_product real_factors

theorem rubi1214r4Nondeg_holdsF_complex : IntegrationNum1.rubi1214r4Nondeg.HoldsF .complex :=
  rubi1214r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_combine complex_product complex_factors

end OSR.Rubi.Section1_1_1_4
