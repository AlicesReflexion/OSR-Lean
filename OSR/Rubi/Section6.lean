module

public import OSR.FractionalPower.Functions
public import OSR.Handoff.HyperbolicVariants
public import OSR.Handoff.Lp37AlgebraBranches
public import OSR.Handoff.Lp37AlgebraPole
public import OSR.Handoff.Lp44HyperRules
public import OSR.Handoff.Lp49HyperProducts
public import OSR.IntegrationBounds
public import OSR.IntegrationNum1.Hyperbolic
public import OSR.IntegrationRec122
public import OSR.IntegrationRec123
public import OSR.IntegrationRec129
public import OSR.IntegrationRec139
public import OSR.IntegrationRec143
public import OSR.IntegrationRec144
public import OSR.IntegrationRec147
public import OSR.IntegrationRec148
public import OSR.IntegrationRec151
public import OSR.IntegrationRec155
public import OSR.IntegrationRec156
public import OSR.IntegrationRec161
public import OSR.IntegrationRec166
public import OSR.IntegrationRec169
public import OSR.IntegrationRec192

@[expose] public section

/-! # RUBI chapter 6: hyperbolic functions

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section6

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem tanh_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .cosh u ≠ 0) :
    HasDerivAt (I.fn .tanh) ((I.fn .cosh u ^ 2)⁻¹) u := by
  have e : I.fn .tanh = fun v => I.fn .sinh v * (I.fn .cosh v)⁻¹ := funext C.tanh_eq
  rw [e]
  refine ((C.sinh u).fun_mul ((C.cosh u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination C.hsq u

private theorem coth_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .sinh u ≠ 0) :
    HasDerivAt (I.fn .coth) (-(I.fn .sinh u ^ 2)⁻¹) u := by
  have e : I.fn .coth = fun v => I.fn .cosh v * (I.fn .sinh v)⁻¹ := funext C.coth_eq
  rw [e]
  refine ((C.cosh u).fun_mul ((C.sinh u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination -C.hsq u

private theorem sech_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .cosh u ≠ 0) :
    HasDerivAt (I.fn .sech) (-(I.fn .sinh u * (I.fn .cosh u ^ 2)⁻¹)) u := by
  have e : I.fn .sech = fun v => (I.fn .cosh v)⁻¹ := funext C.sech_eq
  rw [e]
  refine ((C.cosh u).fun_inv h).congr_deriv ?_
  field_simp

private theorem csch_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .sinh u ≠ 0) :
    HasDerivAt (I.fn .csch) (-(I.fn .cosh u * (I.fn .sinh u ^ 2)⁻¹)) u := by
  have e : I.fn .csch = fun v => (I.fn .sinh v)⁻¹ := funext C.csch_eq
  rw [e]
  refine ((C.sinh u).fun_inv h).congr_deriv ?_
  field_simp

private theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

private theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

private theorem gap_real (m n : ℝ) (hm : ∃ k, Interp.real.toInt? m = some k)
    (hn : ∃ k, Interp.real.toInt? n = some k) (h1 : Interp.real.lt 0 (2 * n))
    (h2 : Interp.real.lt (2 * n) (1 + -m)) : m + 1 ≠ 0 := by
  obtain ⟨j, hj⟩ := hn
  have hj := (Interp.real.toInt?_eq _ _).1 hj
  have h1 : (0 : ℝ) < 2 * n := h1
  have h2 : 2 * n < 1 + -m := h2
  intro h
  have h3 : (0 : ℝ) < j := by rw [← hj]; linarith
  have h4 : (j : ℝ) < 1 := by rw [← hj]; linarith
  have h3 : 0 < j := by exact_mod_cast h3
  have h4 : j < 1 := by exact_mod_cast h4
  omega

private theorem gap_complex (m n : ℂ) (hm : ∃ k, Interp.complex.toInt? m = some k)
    (hn : ∃ k, Interp.complex.toInt? n = some k) (h1 : Interp.complex.lt 0 (2 * n))
    (h2 : Interp.complex.lt (2 * n) (1 + -m)) : m + 1 ≠ 0 := by
  obtain ⟨j, hj⟩ := hn
  have hj := (Interp.complex.toInt?_eq _ _).1 hj
  obtain ⟨-, -, h1⟩ : (0 : ℂ).im = 0 ∧ (2 * n).im = 0 ∧ (0 : ℂ).re < (2 * n).re := h1
  obtain ⟨-, -, h2⟩ : (2 * n).im = 0 ∧ (1 + -m).im = 0 ∧ (2 * n).re < (1 + -m).re := h2
  intro h
  have hm : m = -1 := by linear_combination h
  subst hm hj
  norm_num at h1 h2
  have h3 : 0 < j := by exact_mod_cast h1
  have h4 : (j : ℝ) < 1 := by linarith
  have h4 : j < 1 := by exact_mod_cast h4
  omega

private theorem log_two_ne : Complex.log 2 ≠ 0 := by
  have h : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]
    norm_num
  rw [h]
  exact_mod_cast (Real.log_pos (by norm_num)).ne'

private theorem sinh_one_ne : Complex.sinh 1 ≠ 0 := by
  have h : Complex.sinh 1 = ((Real.sinh 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  exact_mod_cast (Real.sinh_pos_iff.2 one_pos).ne'

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.7.7 #33: splitting into two integrals. -/
private theorem rubi677r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec129.rubi677r33.conditions
      IntegrationRec129.rubi677r33.body IntegrationRec129.rubi677r33.result
      IntegrationRec129.rubi677r33.integrals := by
  intro env hcs t hF
  simp [IntegrationRec129.rubi677r33, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "i" = i at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, he2, he3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_of_closed_neg_one hb4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add h2).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1 h2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize hz4 : f + g * ch1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi677r33_holdsF_real : IntegrationRec129.rubi677r33.HoldsF .real :=
  rubi677r33_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi677r33_holdsF_complex : IntegrationRec129.rubi677r33.HoldsF .complex :=
  rubi677r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.7.7 #24: a half-angle formula, with an integer power. -/
private theorem rubi677r24_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec151.rubi677r24.conditions
      IntegrationRec151.rubi677r24.body IntegrationRec151.rubi677r24.result
      IntegrationRec151.rubi677r24.integrals := by
  intro env hcs t hF
  simp [IntegrationRec151.rubi677r24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1 - 2 * g * h2
  simp only [hs] at hb2 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) k) :
      g ≠ 0 ∧ I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have e2 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨⟨hb1, Filter.Eventually.of_forall fun _ => fc.cosh_def _,
    hb2.mono fun x h => e2 ▸ K.int_defined _ _ (hC x h).2⟩,
    fun Φ h1 => ⟨⟨K.int_defined _ _ two_ne_zero, K.int_defined _ _ hg⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [e2]
  simp only [K.pow_int]
  rw [mul_zpow, mul_zpow, zpow_mul, zpow_ofNat]
  ring

theorem rubi677r24_holdsF_real : IntegrationRec151.rubi677r24.HoldsF .real :=
  rubi677r24_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi677r24_holdsF_complex : IntegrationRec151.rubi677r24.HoldsF .complex :=
  rubi677r24_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.7.7 #25: a half-angle formula, with an integer power. -/
private theorem rubi677r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec151.rubi677r25.conditions
      IntegrationRec151.rubi677r25.body IntegrationRec151.rubi677r25.result
      IntegrationRec151.rubi677r25.integrals := by
  intro env hcs t hF
  simp [IntegrationRec151.rubi677r25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1
  simp only [hs] at hb2 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) k) :
      g ≠ 0 ∧ I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have e2 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨⟨hb1, Filter.Eventually.of_forall fun _ => fc.sinh_def _,
    hb2.mono fun x h => e2 ▸ K.int_defined _ _ (hC x h).2⟩,
    fun Φ h1 => ⟨⟨K.int_defined _ _ two_ne_zero, K.int_defined _ _ hg⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [e2]
  simp only [K.pow_int]
  rw [mul_zpow, mul_zpow, zpow_mul, zpow_ofNat]
  ring

theorem rubi677r25_holdsF_real : IntegrationRec151.rubi677r25.HoldsF .real :=
  rubi677r25_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi677r25_holdsF_complex : IntegrationRec151.rubi677r25.HoldsF .complex :=
  rubi677r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.7.7 #30: a half-angle formula, with integer powers. -/
private theorem rubi677r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec151.rubi677r30.conditions
      IntegrationRec151.rubi677r30.body IntegrationRec151.rubi677r30.result
      IntegrationRec151.rubi677r30.integrals := by
  intro env hcs t hF
  simp [IntegrationRec151.rubi677r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, -, hb3⟩, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -, he2⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hn : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination he2
  subst hn
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1 - 2 * g * h2
  have hS (x : 𝕜) : I.fn .sinh (d + e * x) =
      2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) :=
    (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).2
  simp only [hs, hS] at hb2 hb3 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2)
    ((-k : ℤ) : 𝕜)) :
      g ≠ 0 ∧ I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  have hT (x : 𝕜) (h : P.powDefined (2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹)) k) : I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    intro h1
    simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have hS0 := hT t hb3.self_of_nhds
  refine ⟨⟨hb1, hb2.mono fun x h => fc.tanh_of _ (hC x h).2, (hb2.and hb3).mono fun x h =>
    K.int_defined _ _ ?_⟩, fun Φ h1 => ⟨K.int_defined _ _ hg, ?_⟩⟩
  · rw [fc.tanh_eq]
    exact mul_ne_zero (hT x h.2) (inv_ne_zero (hC x h.1).2)
  refine (h1.const_mul _).congr_deriv ?_
  simp only [K.pow_int, fc.tanh_eq, mul_zpow, zpow_neg, inv_zpow]
  rw [← zpow_natCast, zpow_comm]
  field_simp
  simp only [zpow_natCast]
  field_simp

theorem rubi677r30_holdsF_real : IntegrationRec151.rubi677r30.HoldsF .real :=
  rubi677r30_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi677r30_holdsF_complex : IntegrationRec151.rubi677r30.HoldsF .complex :=
  rubi677r30_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.7 #1: closed form. -/
private theorem rubi677r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec155.rubi677r1.conditions
      IntegrationRec155.rubi677r1.body IntegrationRec155.rubi677r1.result := by
  intro env hcs t hF
  simp [IntegrationRec155.rubi677r1, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (chain (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  clear hb1 hb2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi677r1_holdsF_real : IntegrationRec155.rubi677r1.HoldsF .real :=
  rubi677r1_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rubi677r1_holdsF_complex : IntegrationRec155.rubi677r1.HoldsF .complex :=
  rubi677r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

omit [CharZero 𝕜] in
/-- 6.7.7 #2: closed form. -/
private theorem rubi677r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec155.rubi677r2.conditions
      IntegrationRec155.rubi677r2.body IntegrationRec155.rubi677r2.result := by
  intro env hcs t hF
  simp [IntegrationRec155.rubi677r2, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (chain (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  clear hb1 hb2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi677r2_holdsF_real : IntegrationRec155.rubi677r2.HoldsF .real :=
  rubi677r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rubi677r2_holdsF_complex : IntegrationRec155.rubi677r2.HoldsF .complex :=
  rubi677r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

/-- 6.7.7 #3: lowering `n` by 2. -/
private theorem rubi677r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec155.rubi677r3.conditions
      IntegrationRec155.rubi677r3.body IntegrationRec155.rubi677r3.result
      IntegrationRec155.rubi677r3.integrals := by
  intro env hcs t hF
  simp [IntegrationRec155.rubi677r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d + e * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d + e * x)) (n + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d + e * v)) hb3.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (chain (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.sinh (d + e * t)) n /
    (I.fn Op1.sinh (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb30 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.fn Op1.sinh (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.sinh (d + e * t)) n /
    (I.fn Op1.sinh (d + e * t)) ^ 2 := by
    rw [K.pow_shift hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.sinh (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.sinh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi677r3_holdsF_real : IntegrationRec155.rubi677r3.HoldsF .real :=
  rubi677r3_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real real_ord

theorem rubi677r3_holdsF_complex : IntegrationRec155.rubi677r3.HoldsF .complex :=
  rubi677r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 6.7.7 #4: lowering `n` by 2. -/
private theorem rubi677r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec155.rubi677r4.conditions
      IntegrationRec155.rubi677r4.body IntegrationRec155.rubi677r4.result
      IntegrationRec155.rubi677r4.integrals := by
  intro env hcs t hF
  simp [IntegrationRec155.rubi677r4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hb3.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (chain (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.cosh (d + e * t)) n /
    (I.fn Op1.cosh (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb30 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.fn Op1.cosh (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.cosh (d + e * t)) n /
    (I.fn Op1.cosh (d + e * t)) ^ 2 := by
    rw [K.pow_shift hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi677r4_holdsF_real : IntegrationRec155.rubi677r4.HoldsF .real :=
  rubi677r4_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real real_ord

theorem rubi677r4_holdsF_complex : IntegrationRec155.rubi677r4.HoldsF .complex :=
  rubi677r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 6.7.7 #5: closed form. -/
private theorem rubi677r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi677r5Nondeg.conditions
      IntegrationNum1.rubi677r5Nondeg.body IntegrationNum1.rubi677r5Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi677r5Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add ((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (d + e * t)) (n + 2) = P.pow (I.fn Op1.sinh (d + e * t)) n *
    (I.fn Op1.sinh (d + e * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.sinh (d + e * t)) (n + 1) = P.pow (I.fn Op1.sinh (d + e * t)) n *
    (I.fn Op1.sinh (d + e * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 hp1 hp2
  generalize P.pow (I.fn Op1.sinh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn Op1.sinh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn Op1.sinh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi677r5Nondeg_holdsF_real : IntegrationNum1.rubi677r5Nondeg.HoldsF .real :=
  rubi677r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rubi677r5Nondeg_holdsF_complex : IntegrationNum1.rubi677r5Nondeg.HoldsF .complex :=
  rubi677r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

/-- 6.7.7 #6: closed form. -/
private theorem rubi677r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi677r6Nondeg.conditions
      IntegrationNum1.rubi677r6Nondeg.body IntegrationNum1.rubi677r6Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi677r6Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (d + e * t)) (n + 2) = P.pow (I.fn Op1.cosh (d + e * t)) n *
    (I.fn Op1.cosh (d + e * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.cosh (d + e * t)) (n + 1) = P.pow (I.fn Op1.cosh (d + e * t)) n *
    (I.fn Op1.cosh (d + e * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 hp1 hp2
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi677r6Nondeg_holdsF_real : IntegrationNum1.rubi677r6Nondeg.HoldsF .real :=
  rubi677r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rubi677r6Nondeg_holdsF_complex : IntegrationNum1.rubi677r6Nondeg.HoldsF .complex :=
  rubi677r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

/-- 6.7.7 #30: a half-angle formula, with integer powers. -/
private theorem rubi677r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Lp37AlgebraPole.rubi677r30Nondeg.conditions
      Lp37AlgebraPole.rubi677r30Nondeg.body Lp37AlgebraPole.rubi677r30Nondeg.result
      Lp37AlgebraPole.rubi677r30Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp37AlgebraPole.rubi677r30Nondeg, IntegrationRec151.rubi677r30, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, -, hb3⟩, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -, he2, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hn : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination he2
  subst hn
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1 - 2 * g * h2
  have hS (x : 𝕜) : I.fn .sinh (d + e * x) =
      2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) :=
    (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).2
  simp only [hs, hS] at hb2 hb3 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2)
    ((-k : ℤ) : 𝕜)) :
      g ≠ 0 ∧ I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  have hT (x : 𝕜) (h : P.powDefined (2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹)) k) : I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    intro h1
    simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have hS0 := hT t hb3.self_of_nhds
  refine ⟨⟨hb1, hb2.mono fun x h => fc.tanh_of _ (hC x h).2, (hb2.and hb3).mono fun x h =>
    K.int_defined _ _ ?_⟩, fun Φ h1 => ⟨K.int_defined _ _ hg, ?_⟩⟩
  · rw [fc.tanh_eq]
    exact mul_ne_zero (hT x h.2) (inv_ne_zero (hC x h.1).2)
  refine (h1.const_mul _).congr_deriv ?_
  simp only [K.pow_int, fc.tanh_eq, mul_zpow, zpow_neg, inv_zpow]
  rw [← zpow_natCast, zpow_comm]
  field_simp
  simp only [zpow_natCast]
  field_simp

theorem rubi677r30Nondeg_holdsF_real : Lp37AlgebraPole.rubi677r30Nondeg.HoldsF .real :=
  rubi677r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi677r30Nondeg_holdsF_complex : Lp37AlgebraPole.rubi677r30Nondeg.HoldsF .complex :=
  rubi677r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.12 #19: splitting into two integrals. -/
private theorem rubi6112r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec139.rubi6112r19.conditions
      IntegrationRec139.rubi6112r19.body IntegrationRec139.rubi6112r19.result
      IntegrationRec139.rubi6112r19.integrals := by
  intro env _ t hF
  simp [IntegrationRec139.rubi6112r19, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hdh2 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hdh3 : I.fnDefined Op1.cosh c := fc.cosh_def _
  have hdh4 : I.fnDefined Op1.sinh c := fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.hadd (c + d * P.pow t n) c (d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hsc2 := fc.hsq (d * P.pow t n)
  generalize I.fn Op1.sinh (d * P.pow t n) = sh2 at *
  generalize I.fn Op1.cosh (d * P.pow t n) = ch2 at *
  have hsc4 := fc.hsq c
  generalize I.fn Op1.sinh c = sh3 at *
  generalize I.fn Op1.cosh c = ch3 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi6112r19_holdsF_real : IntegrationRec139.rubi6112r19.HoldsF .real :=
  rubi6112r19_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi6112r19_holdsF_complex : IntegrationRec139.rubi6112r19.HoldsF .complex :=
  rubi6112r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.12 #20: splitting into two integrals. -/
private theorem rubi6112r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec139.rubi6112r20.conditions
      IntegrationRec139.rubi6112r20.body IntegrationRec139.rubi6112r20.result
      IntegrationRec139.rubi6112r20.integrals := by
  intro env _ t hF
  simp [IntegrationRec139.rubi6112r20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hdh2 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hdh3 : I.fnDefined Op1.cosh c := fc.cosh_def _
  have hdh4 : I.fnDefined Op1.sinh c := fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.hadd (c + d * P.pow t n) c (d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hsc2 := fc.hsq (d * P.pow t n)
  generalize I.fn Op1.sinh (d * P.pow t n) = sh2 at *
  generalize I.fn Op1.cosh (d * P.pow t n) = ch2 at *
  have hsc4 := fc.hsq c
  generalize I.fn Op1.sinh c = sh3 at *
  generalize I.fn Op1.cosh c = ch3 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi6112r20_holdsF_real : IntegrationRec139.rubi6112r20.HoldsF .real :=
  rubi6112r20_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi6112r20_holdsF_complex : IntegrationRec139.rubi6112r20.HoldsF .complex :=
  rubi6112r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.12 #27: rewriting as another integral. -/
private theorem rubi6112r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec161.rubi6112r27.conditions
      IntegrationRec161.rubi6112r27.body IntegrationRec161.rubi6112r27.result
      IntegrationRec161.rubi6112r27.integrals := by
  intro env hcs t hF
  simp [IntegrationRec161.rubi6112r27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + n) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (c + d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬P.pow (e) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => c + d * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (e * t) (m + n) = P.pow (e * t) m * P.pow (e * t) n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  simp only [hmp]
  clear hb1 hb2 hb3 hbi hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize P.pow (e * t) (m + n) = W2 at *
  generalize P.pow (e * t) m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow e n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi6112r27_holdsF_real : IntegrationRec161.rubi6112r27.HoldsF .real :=
  rubi6112r27_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem rubi6112r27_holdsF_complex : IntegrationRec161.rubi6112r27.HoldsF .complex :=
  rubi6112r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 6.1.12 #28: rewriting as another integral. -/
private theorem rubi6112r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec161.rubi6112r28.conditions
      IntegrationRec161.rubi6112r28.body IntegrationRec161.rubi6112r28.result
      IntegrationRec161.rubi6112r28.integrals := by
  intro env hcs t hF
  simp [IntegrationRec161.rubi6112r28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + n) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (c + d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬P.pow (e) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => c + d * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (e * t) (m + n) = P.pow (e * t) m * P.pow (e * t) n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  simp only [hmp]
  clear hb1 hb2 hb3 hbi hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize P.pow (e * t) (m + n) = W2 at *
  generalize P.pow (e * t) m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow e n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi6112r28_holdsF_real : IntegrationRec161.rubi6112r28.HoldsF .real :=
  rubi6112r28_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem rubi6112r28_holdsF_complex : IntegrationRec161.rubi6112r28.HoldsF .complex :=
  rubi6112r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

/-- 6.1.12 #29: splitting into two integrals. -/
private theorem rubi6112r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec169.rubi6112r29.conditions
      IntegrationRec169.rubi6112r29.body IntegrationRec169.rubi6112r29.result
      IntegrationRec169.rubi6112r29.integrals := by
  intro env hcs t hF
  simp [IntegrationRec169.rubi6112r29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi6112r29_holdsF_real : IntegrationRec169.rubi6112r29.HoldsF .real :=
  rubi6112r29_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi6112r29_holdsF_complex : IntegrationRec169.rubi6112r29.HoldsF .complex :=
  rubi6112r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 6.1.12 #30: splitting into two integrals. -/
private theorem rubi6112r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec169.rubi6112r30.conditions
      IntegrationRec169.rubi6112r30.body IntegrationRec169.rubi6112r30.result
      IntegrationRec169.rubi6112r30.integrals := by
  intro env hcs t hF
  simp [IntegrationRec169.rubi6112r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi6112r30_holdsF_real : IntegrationRec169.rubi6112r30.HoldsF .real :=
  rubi6112r30_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi6112r30_holdsF_complex : IntegrationRec169.rubi6112r30.HoldsF .complex :=
  rubi6112r30_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 6.1.12 #55: splitting into two integrals. -/
private theorem rubi6112r55_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec169.rubi6112r55.conditions
      IntegrationRec169.rubi6112r55.body IntegrationRec169.rubi6112r55.result
      IntegrationRec169.rubi6112r55.integrals := by
  intro env _ t hF
  simp [IntegrationRec169.rubi6112r55, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi6112r55_holdsF_real : IntegrationRec169.rubi6112r55.HoldsF .real :=
  rubi6112r55_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi6112r55_holdsF_complex : IntegrationRec169.rubi6112r55.HoldsF .complex :=
  rubi6112r55_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.1.12 #56: splitting into two integrals. -/
private theorem rubi6112r56_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec169.rubi6112r56.conditions
      IntegrationRec169.rubi6112r56.body IntegrationRec169.rubi6112r56.result
      IntegrationRec169.rubi6112r56.integrals := by
  intro env _ t hF
  simp [IntegrationRec169.rubi6112r56, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi6112r56_holdsF_real : IntegrationRec169.rubi6112r56.HoldsF .real :=
  rubi6112r56_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi6112r56_holdsF_complex : IntegrationRec169.rubi6112r56.HoldsF .complex :=
  rubi6112r56_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.1.12 #7: splitting into two integrals. -/
private theorem rubi6112r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec169.rubi6112r7.conditions
      IntegrationRec169.rubi6112r7.body IntegrationRec169.rubi6112r7.result
      IntegrationRec169.rubi6112r7.integrals := by
  intro env _ t hF
  simp [IntegrationRec169.rubi6112r7, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 hb2 h1 h2
  have hx1 := fc.exp_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi6112r7_holdsF_real : IntegrationRec169.rubi6112r7.HoldsF .real :=
  rubi6112r7_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi6112r7_holdsF_complex : IntegrationRec169.rubi6112r7.HoldsF .complex :=
  rubi6112r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.1.12 #8: splitting into two integrals. -/
private theorem rubi6112r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec169.rubi6112r8.conditions
      IntegrationRec169.rubi6112r8.body IntegrationRec169.rubi6112r8.result
      IntegrationRec169.rubi6112r8.integrals := by
  intro env _ t hF
  simp [IntegrationRec169.rubi6112r8, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 h1 h2
  have hx1 := fc.exp_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi6112r8_holdsF_real : IntegrationRec169.rubi6112r8.HoldsF .real :=
  rubi6112r8_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi6112r8_holdsF_complex : IntegrationRec169.rubi6112r8.HoldsF .complex :=
  rubi6112r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.1.12 #41: raising `p` by 2. -/
private theorem rubi6112r41Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6112r41Nondeg.conditions
      IntegrationNum1.rubi6112r41Nondeg.body IntegrationNum1.rubi6112r41Nondeg.result
      IntegrationNum1.rubi6112r41Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6112r41Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp'
    (f := fun v => I.fn Op1.sinh (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p * (I.fn Op1.sinh (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p * (I.fn Op1.sinh (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb40 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi6112r41Nondeg_holdsF_real : IntegrationNum1.rubi6112r41Nondeg.HoldsF .real :=
  rubi6112r41Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi6112r41Nondeg_holdsF_complex : IntegrationNum1.rubi6112r41Nondeg.HoldsF .complex :=
  rubi6112r41Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 6.1.12 #42: raising `p` by 2. -/
private theorem rubi6112r42Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6112r42Nondeg.conditions
      IntegrationNum1.rubi6112r42Nondeg.body IntegrationNum1.rubi6112r42Nondeg.result
      IntegrationNum1.rubi6112r42Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6112r42Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add (((K.hasDerivAt_comp'
    (f := fun v => I.fn Op1.cosh (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p * (I.fn Op1.cosh (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p * (I.fn Op1.cosh (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb40 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi6112r42Nondeg_holdsF_real : IntegrationNum1.rubi6112r42Nondeg.HoldsF .real :=
  rubi6112r42Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi6112r42Nondeg_holdsF_complex : IntegrationNum1.rubi6112r42Nondeg.HoldsF .complex :=
  rubi6112r42Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 6.1.12 #35: splitting into two integrals. -/
private theorem rubi6112r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" HyperbolicVariants.rubi6112r35Nondeg.conditions
      HyperbolicVariants.rubi6112r35Nondeg.body HyperbolicVariants.rubi6112r35Nondeg.result
      HyperbolicVariants.rubi6112r35Nondeg.integrals := by
  intro env hcs t hF
  simp [HyperbolicVariants.rubi6112r35Nondeg, IntegrationRec122.rubi6112r35,
    IntegrationBounds.rubi_6_1_12_r35, IntegrationRec122.rubi6112r35, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p ^ 2 = 0 := by grind
  have hg4 : ¬n = 0 := by grind
  have hg5 : ¬p = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n))
    hb4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (chain (f := fun v => a + b * P.pow v n)
    (fc.cosh _) (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n)) hd5.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-1)) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p / (I.fn Op1.sinh (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-2)) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p / (I.fn Op1.sinh (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  field_simp
  grind

theorem rubi6112r35Nondeg_holdsF_real : HyperbolicVariants.rubi6112r35Nondeg.HoldsF .real :=
  rubi6112r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem rubi6112r35Nondeg_holdsF_complex : HyperbolicVariants.rubi6112r35Nondeg.HoldsF .complex :=
  rubi6112r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

/-- 6.1.12 #36: splitting into two integrals. -/
private theorem rubi6112r36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" HyperbolicVariants.rubi6112r36Nondeg.conditions
      HyperbolicVariants.rubi6112r36Nondeg.body HyperbolicVariants.rubi6112r36Nondeg.result
      HyperbolicVariants.rubi6112r36Nondeg.integrals := by
  intro env hcs t hF
  simp [HyperbolicVariants.rubi6112r36Nondeg, IntegrationRec122.rubi6112r36,
    IntegrationBounds.rubi_6_1_12_r36, IntegrationRec122.rubi6112r36, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p ^ 2 = 0 := by grind
  have hg4 : ¬n = 0 := by grind
  have hg5 : ¬p = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n))
    hb4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (chain (f := fun v => a + b * P.pow v n)
    (fc.sinh _) (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n)) hd5.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-1)) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p / (I.fn Op1.cosh (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-2)) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p / (I.fn Op1.cosh (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  field_simp
  grind

theorem rubi6112r36Nondeg_holdsF_real : HyperbolicVariants.rubi6112r36Nondeg.HoldsF .real :=
  rubi6112r36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem rubi6112r36Nondeg_holdsF_complex : HyperbolicVariants.rubi6112r36Nondeg.HoldsF .complex :=
  rubi6112r36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

/-- 6.1.12 #43: splitting into two integrals. -/
private theorem rubi6112r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" HyperbolicVariants.rubi6112r43Nondeg.conditions
      HyperbolicVariants.rubi6112r43Nondeg.body HyperbolicVariants.rubi6112r43Nondeg.result
      HyperbolicVariants.rubi6112r43Nondeg.integrals := by
  intro env hcs t hF
  simp [HyperbolicVariants.rubi6112r43Nondeg, IntegrationRec122.rubi6112r43,
    IntegrationBounds.rubi_6_1_12_r43, IntegrationRec122.rubi6112r43, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, hn1, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬n = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  have hg4 : ¬n ^ 2 = 0 := by grind
  have hg5 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n))
    hd4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p * (I.fn Op1.sinh (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p * (I.fn Op1.sinh (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb40 _ _ 2 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi6112r43Nondeg_holdsF_real : HyperbolicVariants.rubi6112r43Nondeg.HoldsF .real :=
  rubi6112r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem rubi6112r43Nondeg_holdsF_complex : HyperbolicVariants.rubi6112r43Nondeg.HoldsF .complex :=
  rubi6112r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

/-- 6.1.12 #44: splitting into two integrals. -/
private theorem rubi6112r44Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" HyperbolicVariants.rubi6112r44Nondeg.conditions
      HyperbolicVariants.rubi6112r44Nondeg.body HyperbolicVariants.rubi6112r44Nondeg.result
      HyperbolicVariants.rubi6112r44Nondeg.integrals := by
  intro env hcs t hF
  simp [HyperbolicVariants.rubi6112r44Nondeg, IntegrationRec122.rubi6112r44,
    IntegrationBounds.rubi_6_1_12_r44, IntegrationRec122.rubi6112r44, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, hn1, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬n = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  have hg4 : ¬n ^ 2 = 0 := by grind
  have hg5 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n))
    hd4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p * (I.fn Op1.cosh (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p * (I.fn Op1.cosh (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb40 _ _ 2 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi6112r44Nondeg_holdsF_real : HyperbolicVariants.rubi6112r44Nondeg.HoldsF .real :=
  rubi6112r44Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem rubi6112r44Nondeg_holdsF_complex : HyperbolicVariants.rubi6112r44Nondeg.HoldsF .complex :=
  rubi6112r44Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

/-- 6.1.12 #67: raising `p` by 1. -/
private theorem rubi6112r67Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" HyperbolicVariants.rubi6112r67Nondeg.conditions
      HyperbolicVariants.rubi6112r67Nondeg.body HyperbolicVariants.rubi6112r67Nondeg.result
      HyperbolicVariants.rubi6112r67Nondeg.integrals := by
  intro env hcs t hF
  simp [HyperbolicVariants.rubi6112r67Nondeg, IntegrationRec122.rubi6112r67,
    IntegrationBounds.rubi_6_1_12_r67, IntegrationRec122.rubi6112r67, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, ⟨hb2, hb3⟩, hb4⟩, hb5, hb6⟩ := hF
  obtain ⟨ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n)) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hg1 : ¬n = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n)) hd2.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p * (I.fn Op1.sinh (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp2 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp3 : P.pow t (m + (-n)) = P.pow t m * (P.pow t n)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hb5 hb6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) p = W2 at *
  have hsc2 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-n) + 1) = W3 at *
  generalize P.pow t (m + (-n)) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi6112r67Nondeg_holdsF_real : HyperbolicVariants.rubi6112r67Nondeg.HoldsF .real :=
  rubi6112r67Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rubi6112r67Nondeg_holdsF_complex : HyperbolicVariants.rubi6112r67Nondeg.HoldsF .complex :=
  rubi6112r67Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 6.1.12 #68: raising `p` by 1. -/
private theorem rubi6112r68Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" HyperbolicVariants.rubi6112r68Nondeg.conditions
      HyperbolicVariants.rubi6112r68Nondeg.body HyperbolicVariants.rubi6112r68Nondeg.result
      HyperbolicVariants.rubi6112r68Nondeg.integrals := by
  intro env hcs t hF
  simp [HyperbolicVariants.rubi6112r68Nondeg, IntegrationRec122.rubi6112r68,
    IntegrationBounds.rubi_6_1_12_r68, IntegrationRec122.rubi6112r68, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, ⟨hb2, hb3⟩, hb4⟩, hb5, hb6⟩ := hF
  obtain ⟨ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n)) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hg1 : ¬n = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n)) hd2.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p * (I.fn Op1.cosh (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp2 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp3 : P.pow t (m + (-n)) = P.pow t m * (P.pow t n)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hb5 hb6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) p = W2 at *
  have hsc2 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-n) + 1) = W3 at *
  generalize P.pow t (m + (-n)) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi6112r68Nondeg_holdsF_real : HyperbolicVariants.rubi6112r68Nondeg.HoldsF .real :=
  rubi6112r68Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rubi6112r68Nondeg_holdsF_complex : HyperbolicVariants.rubi6112r68Nondeg.HoldsF .complex :=
  rubi6112r68Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 6.1.12 #37: splitting into two integrals. -/
private theorem rubi_6_1_12_r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (hG : ∀ m n : 𝕜, (∃ k, I.toInt? m = some k) → (∃ k, I.toInt? n = some k) → I.lt 0 (2 * n) →
      I.lt (2 * n) (1 + -m) → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" IntegrationBounds.rubi_6_1_12_r37.conditions
      IntegrationBounds.rubi_6_1_12_r37.body IntegrationBounds.rubi_6_1_12_r37.result
      IntegrationBounds.rubi_6_1_12_r37.integrals := by
  intro env hcs t hF
  simp [IntegrationBounds.rubi_6_1_12_r37, IntegrationRec122.rubi6112r37, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2 * n) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (2) (0) (m + 2 * n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (1) (m + n + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬m + 1 = 0 := by exact hG _ _ hi1 hi2 ho1 ho2
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n)) hb4.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n))
    hd5.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-1)) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p / (I.fn Op1.sinh (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-2)) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p / (I.fn Op1.sinh (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + n + 1) = P.pow t m * P.pow t n * t := by
    have h := (PowerAlg.combo K al (1) (1) (1) (m + n + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + 2 * n) = P.pow t m * (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (1) (2) (0) (m + 2 * n) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + n + 1) = W4 at *
  generalize P.pow t (m + 2 * n) = W5 at *
  generalize P.pow t (m + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : m + n + 1 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi_6_1_12_r37_holdsF_real : IntegrationBounds.rubi_6_1_12_r37.HoldsF .real :=
  rubi_6_1_12_r37_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord gap_real

theorem rubi_6_1_12_r37_holdsF_complex : IntegrationBounds.rubi_6_1_12_r37.HoldsF .complex :=
  rubi_6_1_12_r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord gap_complex

/-- 6.1.12 #38: splitting into two integrals. -/
private theorem rubi_6_1_12_r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (hG : ∀ m n : 𝕜, (∃ k, I.toInt? m = some k) → (∃ k, I.toInt? n = some k) → I.lt 0 (2 * n) →
      I.lt (2 * n) (1 + -m) → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" IntegrationBounds.rubi_6_1_12_r38.conditions
      IntegrationBounds.rubi_6_1_12_r38.body IntegrationBounds.rubi_6_1_12_r38.result
      IntegrationBounds.rubi_6_1_12_r38.integrals := by
  intro env hcs t hF
  simp [IntegrationBounds.rubi_6_1_12_r38, IntegrationRec122.rubi6112r38, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2 * n) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (2) (0) (m + 2 * n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (1) (m + n + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬m + 1 = 0 := by exact hG _ _ hi1 hi2 ho1 ho2
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n)) hb4.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n))
    hd5.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-1)) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p / (I.fn Op1.cosh (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-2)) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p / (I.fn Op1.cosh (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + n + 1) = P.pow t m * P.pow t n * t := by
    have h := (PowerAlg.combo K al (1) (1) (1) (m + n + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + 2 * n) = P.pow t m * (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (1) (2) (0) (m + 2 * n) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + n + 1) = W4 at *
  generalize P.pow t (m + 2 * n) = W5 at *
  generalize P.pow t (m + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : m + n + 1 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi_6_1_12_r38_holdsF_real : IntegrationBounds.rubi_6_1_12_r38.HoldsF .real :=
  rubi_6_1_12_r38_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord gap_real

theorem rubi_6_1_12_r38_holdsF_complex : IntegrationBounds.rubi_6_1_12_r38.HoldsF .complex :=
  rubi_6_1_12_r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord gap_complex

/-- 6.7.9 #70: rewriting as another integral. -/
private theorem rubi679r70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec143.rubi679r70.conditions
      IntegrationRec143.rubi679r70.body IntegrationRec143.rubi679r70.result
      IntegrationRec143.rubi679r70.integrals := by
  intro env _ t hF
  simp [IntegrationRec143.rubi679r70, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : a + b * I.fn Op1.sinh (2 * c + 2 * d * x) * 2⁻¹ = a + b * I.fn Op1.sinh
    (c + d * x) * I.fn Op1.cosh (c + d * x) := by
    rw [(fc.hdouble (2 * c + 2 * d * x) (c + d * x) (by ring)).2]
    field_simp
  simp only [hr1] at hF ⊢
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (2 * c + 2 * d * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1
  generalize P.pow (a + b * I.fn Op1.sinh (c + d * t) * I.fn Op1.cosh (c + d * t)) n = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * sh1 * ch1 = z4 at *
  field_simp

theorem rubi679r70_holdsF_real : IntegrationRec143.rubi679r70.HoldsF .real :=
  rubi679r70_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi679r70_holdsF_complex : IntegrationRec143.rubi679r70.HoldsF .complex :=
  rubi679r70_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.7.9 #8: splitting into two integrals. -/
private theorem rubi679r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec147.rubi679r8.conditions
      IntegrationRec147.rubi679r8.body IntegrationRec147.rubi679r8.result
      IntegrationRec147.rubi679r8.integrals := by
  intro env hcs t hF
  simp [IntegrationRec147.rubi679r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, hl1, he1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb50 := K.ne_of_closed_neg_one hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (c + d * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (c + d * t)) (n + (-2)) = P.pow (I.fn Op1.sinh (c + d * t)) n /
    (I.fn Op1.sinh (c + d * t)) ^ 2 := by
    rw [K.pow_shift hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 h2 hp1
  generalize P.pow (I.fn Op1.sinh (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (c + d * t)) n = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * ch1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi679r8_holdsF_real : IntegrationRec147.rubi679r8.HoldsF .real :=
  rubi679r8_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi679r8_holdsF_complex : IntegrationRec147.rubi679r8.HoldsF .complex :=
  rubi679r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex complex_ord

/-- 6.7.9 #16: splitting into two integrals. -/
private theorem rubi679r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec147.rubi679r16.conditions
      IntegrationRec147.rubi679r16.body IntegrationRec147.rubi679r16.result
      IntegrationRec147.rubi679r16.integrals := by
  intro env hcs t hF
  simp [IntegrationRec147.rubi679r16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb50 := K.ne_of_closed_neg_one hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdfcoth := hb2.mono fun x h => fc.coth_of _ (fc.csch_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.csch (c + d * t)) (n + 2) = P.pow (I.fn Op1.csch (c + d * t)) n *
    (I.fn Op1.csch (c + d * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.csch (c + d * t)) (n + 1) = P.pow (I.fn Op1.csch (c + d * t)) n *
    (I.fn Op1.csch (c + d * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow ((I.fn Op1.sinh (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.fn Op1.sinh (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.fn Op1.sinh (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz5 : a + b * ch1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi679r16_holdsF_real : IntegrationRec147.rubi679r16.HoldsF .real :=
  rubi679r16_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi679r16_holdsF_complex : IntegrationRec147.rubi679r16.HoldsF .complex :=
  rubi679r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 6.7.9 #91: splitting into two integrals. -/
private theorem rubi679r91_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec169.rubi679r91.conditions
      IntegrationRec169.rubi679r91.body IntegrationRec169.rubi679r91.result
      IntegrationRec169.rubi679r91.integrals := by
  intro env _ t hF
  simp [IntegrationRec169.rubi679r91, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_neg_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi679r91_holdsF_real : IntegrationRec169.rubi679r91.HoldsF .real :=
  rubi679r91_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.9 #92: splitting into two integrals. -/
private theorem rubi679r92_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec169.rubi679r92.conditions
      IntegrationRec169.rubi679r92.body IntegrationRec169.rubi679r92.result
      IntegrationRec169.rubi679r92.integrals := by
  intro env _ t hF
  simp [IntegrationRec169.rubi679r92, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_neg_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi679r92_holdsF_real : IntegrationRec169.rubi679r92.HoldsF .real :=
  rubi679r92_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.9 #93: splitting into two integrals. -/
private theorem rubi679r93_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec169.rubi679r93.conditions
      IntegrationRec169.rubi679r93.body IntegrationRec169.rubi679r93.result
      IntegrationRec169.rubi679r93.integrals := by
  intro env _ t hF
  simp [IntegrationRec169.rubi679r93, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1 h2
  have hx1 := fc.exp_neg_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi679r93_holdsF_real : IntegrationRec169.rubi679r93.HoldsF .real :=
  rubi679r93_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.9 #94: splitting into two integrals. -/
private theorem rubi679r94_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec169.rubi679r94.conditions
      IntegrationRec169.rubi679r94.body IntegrationRec169.rubi679r94.result
      IntegrationRec169.rubi679r94.integrals := by
  intro env _ t hF
  simp [IntegrationRec169.rubi679r94, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1 h2
  have hx1 := fc.exp_neg_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi679r94_holdsF_real : IntegrationRec169.rubi679r94.HoldsF .real :=
  rubi679r94_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.1.11 #19: reversing a binomial with integer exponents. -/
private theorem rubi6111r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec144.rubi6111r19.conditions
      IntegrationRec144.rubi6111r19.body IntegrationRec144.rubi6111r19.result
      IntegrationRec144.rubi6111r19.integrals := by
  intro env hcs t hF
  simp [IntegrationRec144.rubi6111r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨⟨j, hj⟩, -, ⟨k, hk⟩, -⟩ := hcs
  have hj := (I.toInt?_eq _ _).1 hj
  have hk := (I.toInt?_eq _ _).1 hk
  subst hj hk
  have e1 : m + (k : 𝕜) * j = m + ((k * j : ℤ) : 𝕜) := by push_cast; ring
  have e2 : -(k : 𝕜) = ((-k : ℤ) : 𝕜) := by push_cast; ring
  have hB (x : 𝕜) (hx : x ≠ 0) : b + a * x ^ (-k) = (a + b * x ^ k) * (x ^ k)⁻¹ := by
    rw [zpow_neg, add_mul, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hx)]
    ring
  rw [e1, e2]
  simp only [K.pow_int] at *
  refine ⟨⟨⟨hb1.mono fun x h => K.shift_defined _ _ _ h,
    hb1.mono fun x h => K.int_defined _ _ (K.ne_zero _ _ h), (hb1.and hb3).mono fun x h =>
      K.int_defined _ _ ?_⟩, hb4⟩, fun Φ h1 => h1.congr_deriv ?_⟩
  · have hx := K.ne_zero _ _ h.1
    rw [hB x hx]
    exact mul_ne_zero (K.ne_zero _ _ h.2) (inv_ne_zero (zpow_ne_zero k hx))
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  rw [hB t ht, K.pow_add_int _ _ _ ht, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

theorem rubi6111r19_holdsF_real : IntegrationRec144.rubi6111r19.HoldsF .real :=
  rubi6111r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6111r19_holdsF_complex : IntegrationRec144.rubi6111r19.HoldsF .complex :=
  rubi6111r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 6.1.11 #20: reversing a binomial with integer exponents. -/
private theorem rubi6111r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec144.rubi6111r20.conditions
      IntegrationRec144.rubi6111r20.body IntegrationRec144.rubi6111r20.result
      IntegrationRec144.rubi6111r20.integrals := by
  intro env hcs t hF
  simp [IntegrationRec144.rubi6111r20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨⟨j, hj⟩, -, ⟨k, hk⟩, -⟩ := hcs
  have hj := (I.toInt?_eq _ _).1 hj
  have hk := (I.toInt?_eq _ _).1 hk
  subst hj hk
  have e1 : m + (k : 𝕜) * j = m + ((k * j : ℤ) : 𝕜) := by push_cast; ring
  have e2 : -(k : 𝕜) = ((-k : ℤ) : 𝕜) := by push_cast; ring
  have hB (x : 𝕜) (hx : x ≠ 0) : b + a * x ^ (-k) = (a + b * x ^ k) * (x ^ k)⁻¹ := by
    rw [zpow_neg, add_mul, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hx)]
    ring
  rw [e1, e2]
  simp only [K.pow_int] at *
  refine ⟨⟨⟨hb1.mono fun x h => K.shift_defined _ _ _ h,
    hb1.mono fun x h => K.int_defined _ _ (K.ne_zero _ _ h), (hb1.and hb3).mono fun x h =>
      K.int_defined _ _ ?_⟩, hb4⟩, fun Φ h1 => h1.congr_deriv ?_⟩
  · have hx := K.ne_zero _ _ h.1
    rw [hB x hx]
    exact mul_ne_zero (K.ne_zero _ _ h.2) (inv_ne_zero (zpow_ne_zero k hx))
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  rw [hB t ht, K.pow_add_int _ _ _ ht, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

theorem rubi6111r20_holdsF_real : IntegrationRec144.rubi6111r20.HoldsF .real :=
  rubi6111r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6111r20_holdsF_complex : IntegrationRec144.rubi6111r20.HoldsF .complex :=
  rubi6111r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #13: raising `p` by 1. -/
private theorem rubi6111r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6111r13Nondeg.conditions
      IntegrationNum1.rubi6111r13Nondeg.body IntegrationNum1.rubi6111r13Nondeg.result
      IntegrationNum1.rubi6111r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6111r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, he1, hl1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x m :=
    hb2.mono fun x h => K.defined_of_eq (-1) h (by push_cast; linear_combination (1) * he1)
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk + (1) * he1⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t m hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (c + d * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (chain (f := fun v => c + d * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t m = P.pow t n * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow e m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W4 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi6111r13Nondeg_holdsF_real : IntegrationNum1.rubi6111r13Nondeg.HoldsF .real :=
  rubi6111r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi6111r13Nondeg_holdsF_complex : IntegrationNum1.rubi6111r13Nondeg.HoldsF .complex :=
  rubi6111r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

omit [CharZero 𝕜] in
/-- 6.1.11 #14: raising `p` by 1. -/
private theorem rubi6111r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6111r14Nondeg.conditions
      IntegrationNum1.rubi6111r14Nondeg.body IntegrationNum1.rubi6111r14Nondeg.result
      IntegrationNum1.rubi6111r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6111r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, he1, hl1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x m :=
    hb2.mono fun x h => K.defined_of_eq (-1) h (by push_cast; linear_combination (1) * he1)
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk + (1) * he1⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t m hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (c + d * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (chain (f := fun v => c + d * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t m = P.pow t n * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow e m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W4 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi6111r14Nondeg_holdsF_real : IntegrationNum1.rubi6111r14Nondeg.HoldsF .real :=
  rubi6111r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi6111r14Nondeg_holdsF_complex : IntegrationNum1.rubi6111r14Nondeg.HoldsF .complex :=
  rubi6111r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 6.7.6 #5: splitting into two integrals. -/
private theorem rubi676r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec148.rubi676r5.conditions
      IntegrationRec148.rubi676r5.body IntegrationRec148.rubi676r5.result
      IntegrationRec148.rubi676r5.integrals := by
  intro env hcs t hF
  simp [IntegrationRec148.rubi676r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.coth_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.coth (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.coth (a + b * t)) (p + (-2)) = P.pow (I.fn Op1.coth (a + b * t)) p /
    (I.fn Op1.coth (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn Op1.cosh (a + b * t)) (n + (-2)) = P.pow (I.fn Op1.cosh (a + b * t)) n /
    (I.fn Op1.cosh (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.coth_eq] at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) p = W2 at *
  generalize P.pow (I.fn Op1.cosh (a + b * t)) (n + (-2)) = W3 at *
  generalize P.pow (I.fn Op1.cosh (a + b * t)) n = W4 at *
  have hsc4 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W5 at *
  generalize hz1 : c + d * t = z1 at *
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi676r5_holdsF_real : IntegrationRec148.rubi676r5.HoldsF .real :=
  rubi676r5_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r5_holdsF_complex : IntegrationRec148.rubi676r5.HoldsF .complex :=
  rubi676r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex OrdCalc.complex

/-- 6.7.6 #10: splitting into two integrals. -/
private theorem rubi676r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec148.rubi676r10.conditions
      IntegrationRec148.rubi676r10.body IntegrationRec148.rubi676r10.result
      IntegrationRec148.rubi676r10.integrals := by
  intro env hcs t hF
  simp [IntegrationRec148.rubi676r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.tanh (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add (h2.fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.tanh (a + b * t)) (p + (-2)) = P.pow (I.fn Op1.tanh (a + b * t)) p /
    (I.fn Op1.tanh (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (I.fn Op1.sinh (a + b * t) * (I.fn Op1.cosh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * t) * (I.fn Op1.cosh (a + b * t))⁻¹) p = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi676r10_holdsF_real : IntegrationRec148.rubi676r10.HoldsF .real :=
  rubi676r10_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r10_holdsF_complex : IntegrationRec148.rubi676r10.HoldsF .complex :=
  rubi676r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 6.7.6 #11: splitting into two integrals. -/
private theorem rubi676r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec148.rubi676r11.conditions
      IntegrationRec148.rubi676r11.body IntegrationRec148.rubi676r11.result
      IntegrationRec148.rubi676r11.integrals := by
  intro env hcs t hF
  simp [IntegrationRec148.rubi676r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tanh_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.tanh (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add (h2.fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.tanh (a + b * t)) (p + (-2)) = P.pow (I.fn Op1.tanh (a + b * t)) p /
    (I.fn Op1.tanh (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn Op1.sech (a + b * t)) (n + 2) = P.pow (I.fn Op1.sech (a + b * t)) n *
    (I.fn Op1.sech (a + b * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (I.fn Op1.sinh (a + b * t) * (I.fn Op1.cosh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * t) * (I.fn Op1.cosh (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.fn Op1.cosh (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.fn Op1.cosh (a + b * t))⁻¹) n = W4 at *
  have hsc4 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W5 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi676r11_holdsF_real : IntegrationRec148.rubi676r11.HoldsF .real :=
  rubi676r11_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r11_holdsF_complex : IntegrationRec148.rubi676r11.HoldsF .complex :=
  rubi676r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 6.7.6 #12: splitting into two integrals. -/
private theorem rubi676r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec148.rubi676r12.conditions
      IntegrationRec148.rubi676r12.body IntegrationRec148.rubi676r12.result
      IntegrationRec148.rubi676r12.integrals := by
  intro env hcs t hF
  simp [IntegrationRec148.rubi676r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.coth (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.coth (a + b * t)) (p + (-2)) = P.pow (I.fn Op1.coth (a + b * t)) p /
    (I.fn Op1.coth (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) p = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi676r12_holdsF_real : IntegrationRec148.rubi676r12.HoldsF .real :=
  rubi676r12_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r12_holdsF_complex : IntegrationRec148.rubi676r12.HoldsF .complex :=
  rubi676r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 6.7.6 #13: splitting into two integrals. -/
private theorem rubi676r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec148.rubi676r13.conditions
      IntegrationRec148.rubi676r13.body IntegrationRec148.rubi676r13.result
      IntegrationRec148.rubi676r13.integrals := by
  intro env hcs t hF
  simp [IntegrationRec148.rubi676r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.coth_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.coth (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (h1.fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.coth (a + b * t)) (p + (-2)) = P.pow (I.fn Op1.coth (a + b * t)) p /
    (I.fn Op1.coth (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn Op1.csch (a + b * t)) (n + 2) = P.pow (I.fn Op1.csch (a + b * t)) n *
    (I.fn Op1.csch (a + b * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.fn Op1.sinh (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.fn Op1.sinh (a + b * t))⁻¹) n = W4 at *
  have hsc4 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W5 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi676r13_holdsF_real : IntegrationRec148.rubi676r13.HoldsF .real :=
  rubi676r13_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r13_holdsF_complex : IntegrationRec148.rubi676r13.HoldsF .complex :=
  rubi676r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #16: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi676r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r16Nondeg.conditions
      IntegrationNum1.rubi676r16Nondeg.body IntegrationNum1.rubi676r16Nondeg.result
      IntegrationNum1.rubi676r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.sinh (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.sinh (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.sinh (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.sinh (c + d * t)) n * (a + b * I.fn Op1.sinh (c + d * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.sinh (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.sinh (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * sh1 = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi676r16Nondeg_holdsF_real : IntegrationNum1.rubi676r16Nondeg.HoldsF .real :=
  rubi676r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r16Nondeg_holdsF_complex : IntegrationNum1.rubi676r16Nondeg.HoldsF .complex :=
  rubi676r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #17: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi676r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r17Nondeg.conditions
      IntegrationNum1.rubi676r17Nondeg.body IntegrationNum1.rubi676r17Nondeg.result
      IntegrationNum1.rubi676r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.cosh (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.cosh (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.cosh (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.cosh (c + d * t)) n * (a + b * I.fn Op1.cosh (c + d * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.cosh (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.cosh (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * ch1 = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi676r17Nondeg_holdsF_real : IntegrationNum1.rubi676r17Nondeg.HoldsF .real :=
  rubi676r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r17Nondeg_holdsF_complex : IntegrationNum1.rubi676r17Nondeg.HoldsF .complex :=
  rubi676r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #1: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi676r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r1Nondeg.conditions
      IntegrationNum1.rubi676r1Nondeg.body IntegrationNum1.rubi676r1Nondeg.result
      IntegrationNum1.rubi676r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (a + b * t)) (n + 1) = P.pow (I.fn Op1.sinh (a + b * t)) n *
    (I.fn Op1.sinh (a + b * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.sinh (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * t)) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi676r1Nondeg_holdsF_real : IntegrationNum1.rubi676r1Nondeg.HoldsF .real :=
  rubi676r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r1Nondeg_holdsF_complex : IntegrationNum1.rubi676r1Nondeg.HoldsF .complex :=
  rubi676r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #2: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi676r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r2Nondeg.conditions
      IntegrationNum1.rubi676r2Nondeg.body IntegrationNum1.rubi676r2Nondeg.result
      IntegrationNum1.rubi676r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (a + b * t)) (n + 1) = P.pow (I.fn Op1.cosh (a + b * t)) n *
    (I.fn Op1.cosh (a + b * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.cosh (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * t)) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi676r2Nondeg_holdsF_real : IntegrationNum1.rubi676r2Nondeg.HoldsF .real :=
  rubi676r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r2Nondeg_holdsF_complex : IntegrationNum1.rubi676r2Nondeg.HoldsF .complex :=
  rubi676r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #18: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi676r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r18Nondeg.conditions
      IntegrationNum1.rubi676r18Nondeg.body IntegrationNum1.rubi676r18Nondeg.result
      IntegrationNum1.rubi676r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.tanh (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.tanh (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (tanh_d fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.tanh (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.tanh (c + d * t)) n * (a + b * I.fn Op1.tanh (c + d * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (a + b * (I.fn Op1.sinh (c + d * t) * (I.fn Op1.cosh (c + d * t))⁻¹)) (n + 1) =
    W1 at *
  generalize P.pow (a + b * (I.fn Op1.sinh (c + d * t) * (I.fn Op1.cosh (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (sh1 * ch1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi676r18Nondeg_holdsF_real : IntegrationNum1.rubi676r18Nondeg.HoldsF .real :=
  rubi676r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r18Nondeg_holdsF_complex : IntegrationNum1.rubi676r18Nondeg.HoldsF .complex :=
  rubi676r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #19: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi676r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r19Nondeg.conditions
      IntegrationNum1.rubi676r19Nondeg.body IntegrationNum1.rubi676r19Nondeg.result
      IntegrationNum1.rubi676r19Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.coth (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.coth (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (coth_d fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.coth (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.coth (c + d * t)) n * (a + b * I.fn Op1.coth (c + d * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (a + b * (I.fn Op1.cosh (c + d * t) * (I.fn Op1.sinh (c + d * t))⁻¹)) (n + 1) =
    W1 at *
  generalize P.pow (a + b * (I.fn Op1.cosh (c + d * t) * (I.fn Op1.sinh (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (ch1 * sh1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi676r19Nondeg_holdsF_real : IntegrationNum1.rubi676r19Nondeg.HoldsF .real :=
  rubi676r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r19Nondeg_holdsF_complex : IntegrationNum1.rubi676r19Nondeg.HoldsF .complex :=
  rubi676r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #20: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi676r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r20Nondeg.conditions
      IntegrationNum1.rubi676r20Nondeg.body IntegrationNum1.rubi676r20Nondeg.result
      IntegrationNum1.rubi676r20Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := fc.sech_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.sech (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.sech (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (sech_d fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.sech (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.sech (c + d * t)) n * (a + b * I.fn Op1.sech (c + d * t)) ^ 1 :=
    K.pow_shift hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (a + b * (I.fn Op1.cosh (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.fn Op1.cosh (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * ch1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi676r20Nondeg_holdsF_real : IntegrationNum1.rubi676r20Nondeg.HoldsF .real :=
  rubi676r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r20Nondeg_holdsF_complex : IntegrationNum1.rubi676r20Nondeg.HoldsF .complex :=
  rubi676r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #21: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi676r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r21Nondeg.conditions
      IntegrationNum1.rubi676r21Nondeg.body IntegrationNum1.rubi676r21Nondeg.result
      IntegrationNum1.rubi676r21Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := fc.csch_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csch (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csch (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (csch_d fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csch (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.csch (c + d * t)) n * (a + b * I.fn Op1.csch (c + d * t)) ^ 1 :=
    K.pow_shift hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (a + b * (I.fn Op1.sinh (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.fn Op1.sinh (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sh1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi676r21Nondeg_holdsF_real : IntegrationNum1.rubi676r21Nondeg.HoldsF .real :=
  rubi676r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r21Nondeg_holdsF_complex : IntegrationNum1.rubi676r21Nondeg.HoldsF .complex :=
  rubi676r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #6: lowering `m` by 1. -/
private theorem rubi676r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r6Nondeg.conditions
      IntegrationNum1.rubi676r6Nondeg.body IntegrationNum1.rubi676r6Nondeg.result
      IntegrationNum1.rubi676r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tanh_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sech (a + b * v)) hb3.self_of_nhds
    (chain (f := fun v => a + b * v) (sech_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow ((I.fn Op1.cosh (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi676r6Nondeg_holdsF_real : IntegrationNum1.rubi676r6Nondeg.HoldsF .real :=
  rubi676r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r6Nondeg_holdsF_complex : IntegrationNum1.rubi676r6Nondeg.HoldsF .complex :=
  rubi676r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #7: lowering `m` by 1. -/
private theorem rubi676r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r7Nondeg.conditions
      IntegrationNum1.rubi676r7Nondeg.body IntegrationNum1.rubi676r7Nondeg.result
      IntegrationNum1.rubi676r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.coth_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csch (a + b * v)) hb3.self_of_nhds
    (chain (f := fun v => a + b * v) (csch_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow ((I.fn Op1.sinh (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi676r7Nondeg_holdsF_real : IntegrationNum1.rubi676r7Nondeg.HoldsF .real :=
  rubi676r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r7Nondeg_holdsF_complex : IntegrationNum1.rubi676r7Nondeg.HoldsF .complex :=
  rubi676r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #8: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi676r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r8Nondeg.conditions
      IntegrationNum1.rubi676r8Nondeg.body IntegrationNum1.rubi676r8Nondeg.result
      IntegrationNum1.rubi676r8Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.tanh (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.tanh (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (tanh_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.tanh (a + b * t)) (n + 1) = P.pow (I.fn Op1.tanh (a + b * t)) n *
    (I.fn Op1.tanh (a + b * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (I.fn Op1.sinh (a + b * t) * (I.fn Op1.cosh (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * t) * (I.fn Op1.cosh (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi676r8Nondeg_holdsF_real : IntegrationNum1.rubi676r8Nondeg.HoldsF .real :=
  rubi676r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r8Nondeg_holdsF_complex : IntegrationNum1.rubi676r8Nondeg.HoldsF .complex :=
  rubi676r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #9: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi676r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi676r9Nondeg.conditions
      IntegrationNum1.rubi676r9Nondeg.body IntegrationNum1.rubi676r9Nondeg.result
      IntegrationNum1.rubi676r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi676r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.coth (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.coth (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (coth_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.coth (a + b * t)) (n + 1) = P.pow (I.fn Op1.coth (a + b * t)) n *
    (I.fn Op1.coth (a + b * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi676r9Nondeg_holdsF_real : IntegrationNum1.rubi676r9Nondeg.HoldsF .real :=
  rubi676r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi676r9Nondeg_holdsF_complex : IntegrationNum1.rubi676r9Nondeg.HoldsF .complex :=
  rubi676r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 6.7.8 #3: closed form. -/
private theorem rubi678r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationRec156.rubi678r3.conditions
      IntegrationRec156.rubi678r3.body IntegrationRec156.rubi678r3.result := by
  intro env hcs t hF
  simp [IntegrationRec156.rubi678r3, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.sinh _) ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.cosh _) ((((chain (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi678r3_holdsF_real : IntegrationRec156.rubi678r3.HoldsF .real :=
  rubi678r3_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #4: closed form. -/
private theorem rubi678r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationRec156.rubi678r4.conditions
      IntegrationRec156.rubi678r4.body IntegrationRec156.rubi678r4.result := by
  intro env hcs t hF
  simp [IntegrationRec156.rubi678r4, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.cosh _) ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.sinh _) ((((chain (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi678r4_holdsF_real : IntegrationRec156.rubi678r4.HoldsF .real :=
  rubi678r4_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #5: lowering `p` by 2. -/
private theorem rubi678r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec156.rubi678r5.conditions
      IntegrationRec156.rubi678r5.body IntegrationRec156.rubi678r5.result
      IntegrationRec156.rubi678r5.integrals := by
  intro env hcs t hF
  simp [IntegrationRec156.rubi678r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_neg).fun_add
    (((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.cosh _) ((((chain (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow v n))))
    hd2.self_of_nhds (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W4 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi678r5_holdsF_real : IntegrationRec156.rubi678r5.HoldsF .real :=
  rubi678r5_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real real_ord

/-- 6.7.8 #6: lowering `p` by 2. -/
private theorem rubi678r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec156.rubi678r6.conditions
      IntegrationRec156.rubi678r6.body IntegrationRec156.rubi678r6.result
      IntegrationRec156.rubi678r6.integrals := by
  intro env hcs t hF
  simp [IntegrationRec156.rubi678r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_neg).fun_add
    (((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow v n)))) hd2.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W4 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi678r6_holdsF_real : IntegrationRec156.rubi678r6.HoldsF .real :=
  rubi678r6_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real real_ord

/-- 6.7.8 #49: rewriting as another integral. -/
private theorem rubi678r49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi678r49Nondeg.conditions
      IntegrationNum1.rubi678r49Nondeg.body IntegrationNum1.rubi678r49Nondeg.result
      IntegrationNum1.rubi678r49Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi678r49Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, ⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := lc.ln_ne _ hb5.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a * P.pow x n * I.ln (b * x)) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((chain (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (chain (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 h1 hp1
  have hsc0 := fc.hsq (a * P.pow t n * I.ln (b * t))
  generalize I.fn Op1.sinh (a * P.pow t n * I.ln (b * t)) = sh1 at *
  generalize I.fn Op1.cosh (a * P.pow t n * I.ln (b * t)) = ch1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rubi678r49Nondeg_holdsF_real : IntegrationNum1.rubi678r49Nondeg.HoldsF .real :=
  rubi678r49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #50: rewriting as another integral. -/
private theorem rubi678r50Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi678r50Nondeg.conditions
      IntegrationNum1.rubi678r50Nondeg.body IntegrationNum1.rubi678r50Nondeg.result
      IntegrationNum1.rubi678r50Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi678r50Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, ⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := lc.ln_ne _ hb5.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a * P.pow x n * I.ln (b * x)) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((chain (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (chain (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 h1 hp1
  have hsc0 := fc.hsq (a * P.pow t n * I.ln (b * t))
  generalize I.fn Op1.sinh (a * P.pow t n * I.ln (b * t)) = sh1 at *
  generalize I.fn Op1.cosh (a * P.pow t n * I.ln (b * t)) = ch1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rubi678r50Nondeg_holdsF_real : IntegrationNum1.rubi678r50Nondeg.HoldsF .real :=
  rubi678r50Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #13: closed form. -/
private theorem rubi678r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi678r13Nondeg.conditions
      IntegrationNum1.rubi678r13Nondeg.body IntegrationNum1.rubi678r13Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi678r13Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_add
    ((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 hp1
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi678r13Nondeg_holdsF_real : IntegrationNum1.rubi678r13Nondeg.HoldsF .real :=
  rubi678r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #14: closed form. -/
private theorem rubi678r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi678r14Nondeg.conditions
      IntegrationNum1.rubi678r14Nondeg.body IntegrationNum1.rubi678r14Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi678r14Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_add
    ((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 hp1
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi678r14Nondeg_holdsF_real : IntegrationNum1.rubi678r14Nondeg.HoldsF .real :=
  rubi678r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #15: lowering `p` by 2. -/
private theorem rubi678r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi678r15Nondeg.conditions
      IntegrationNum1.rubi678r15Nondeg.body IntegrationNum1.rubi678r15Nondeg.result
      IntegrationNum1.rubi678r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi678r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-1)) :=
    hb5.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow v n))))
    hb5.self_of_nhds (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow v n))))
    hd3.self_of_nhds (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) ^ 1 := by
    rw [K.pow_shift hb50 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) ^ 2 := by
    rw [K.pow_shift hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi678r15Nondeg_holdsF_real : IntegrationNum1.rubi678r15Nondeg.HoldsF .real :=
  rubi678r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real
    real_ord

/-- 6.7.8 #16: lowering `p` by 2. -/
private theorem rubi678r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi678r16Nondeg.conditions
      IntegrationNum1.rubi678r16Nondeg.body IntegrationNum1.rubi678r16Nondeg.result
      IntegrationNum1.rubi678r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi678r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-1)) :=
    hb5.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow v n))))
    hb5.self_of_nhds (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow v n))))
    hd3.self_of_nhds (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 1 := by
    rw [K.pow_shift hb50 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 2 := by
    rw [K.pow_shift hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi678r16Nondeg_holdsF_real : IntegrationNum1.rubi678r16Nondeg.HoldsF .real :=
  rubi678r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real
    real_ord

/-- 6.7.8 #3: closed form. -/
private theorem rubi678r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" Lp37AlgebraBranches.rubi678r3Nondeg.conditions
      Lp37AlgebraBranches.rubi678r3Nondeg.body Lp37AlgebraBranches.rubi678r3Nondeg.result := by
  intro env hcs t hF
  simp [Lp37AlgebraBranches.rubi678r3Nondeg, IntegrationRec156.rubi678r3, CondF, DefinedF, evalF]
    at hcs hF ⊢
  generalize env "CondF" = CondF, env "ReauthLog" = ReauthLog, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "env" = env, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.sinh _) ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.cosh _) ((((chain (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi678r3Nondeg_holdsF_real : Lp37AlgebraBranches.rubi678r3Nondeg.HoldsF .real :=
  rubi678r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #4: closed form. -/
private theorem rubi678r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" Lp37AlgebraBranches.rubi678r4Nondeg.conditions
      Lp37AlgebraBranches.rubi678r4Nondeg.body Lp37AlgebraBranches.rubi678r4Nondeg.result := by
  intro env hcs t hF
  simp [Lp37AlgebraBranches.rubi678r4Nondeg, IntegrationRec156.rubi678r4, CondF, DefinedF, evalF]
    at hcs hF ⊢
  generalize env "CondF" = CondF, env "ReauthLog" = ReauthLog, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "env" = env, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.cosh _) ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.sinh _) ((((chain (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi678r4Nondeg_holdsF_real : Lp37AlgebraBranches.rubi678r4Nondeg.HoldsF .real :=
  rubi678r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.1.13 #15: raising `m` by 2. -/
private theorem rubi6113r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6113r15Nondeg.conditions
      IntegrationNum1.rubi6113r15Nondeg.body IntegrationNum1.rubi6113r15Nondeg.result
      IntegrationNum1.rubi6113r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6113r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, he1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sinh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn Op1.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi6113r15Nondeg_holdsF_real : IntegrationNum1.rubi6113r15Nondeg.HoldsF .real :=
  rubi6113r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi6113r15Nondeg_holdsF_complex : IntegrationNum1.rubi6113r15Nondeg.HoldsF .complex :=
  rubi6113r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 6.1.13 #16: raising `m` by 2. -/
private theorem rubi6113r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6113r16Nondeg.conditions
      IntegrationNum1.rubi6113r16Nondeg.body IntegrationNum1.rubi6113r16Nondeg.result
      IntegrationNum1.rubi6113r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6113r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, he1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cosh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn Op1.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi6113r16Nondeg_holdsF_real : IntegrationNum1.rubi6113r16Nondeg.HoldsF .real :=
  rubi6113r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi6113r16Nondeg_holdsF_complex : IntegrationNum1.rubi6113r16Nondeg.HoldsF .complex :=
  rubi6113r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 6.1.13 #11: lowering `m` by 2. -/
private theorem rubi6113r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6113r11Nondeg.conditions
      IntegrationNum1.rubi6113r11Nondeg.body IntegrationNum1.rubi6113r11Nondeg.result
      IntegrationNum1.rubi6113r11Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6113r11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, he1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cosh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn Op1.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi6113r11Nondeg_holdsF_real : IntegrationNum1.rubi6113r11Nondeg.HoldsF .real :=
  rubi6113r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi6113r11Nondeg_holdsF_complex : IntegrationNum1.rubi6113r11Nondeg.HoldsF .complex :=
  rubi6113r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 6.1.13 #12: lowering `m` by 2. -/
private theorem rubi6113r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6113r12Nondeg.conditions
      IntegrationNum1.rubi6113r12Nondeg.body IntegrationNum1.rubi6113r12Nondeg.result
      IntegrationNum1.rubi6113r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6113r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, he1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sinh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn Op1.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi6113r12Nondeg_holdsF_real : IntegrationNum1.rubi6113r12Nondeg.HoldsF .real :=
  rubi6113r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi6113r12Nondeg_holdsF_complex : IntegrationNum1.rubi6113r12Nondeg.HoldsF .complex :=
  rubi6113r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 6.1.13 #13: splitting into two integrals. -/
private theorem rubi6113r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6113r13Nondeg.conditions
      IntegrationNum1.rubi6113r13Nondeg.body IntegrationNum1.rubi6113r13Nondeg.result
      IntegrationNum1.rubi6113r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6113r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cosh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn Op1.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi6113r13Nondeg_holdsF_real : IntegrationNum1.rubi6113r13Nondeg.HoldsF .real :=
  rubi6113r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi6113r13Nondeg_holdsF_complex : IntegrationNum1.rubi6113r13Nondeg.HoldsF .complex :=
  rubi6113r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 6.1.13 #14: splitting into two integrals. -/
private theorem rubi6113r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6113r14Nondeg.conditions
      IntegrationNum1.rubi6113r14Nondeg.body IntegrationNum1.rubi6113r14Nondeg.result
      IntegrationNum1.rubi6113r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6113r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sinh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn Op1.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi6113r14Nondeg_holdsF_real : IntegrationNum1.rubi6113r14Nondeg.HoldsF .real :=
  rubi6113r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi6113r14Nondeg_holdsF_complex : IntegrationNum1.rubi6113r14Nondeg.HoldsF .complex :=
  rubi6113r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 6.1.13 #17: splitting into two integrals. -/
private theorem rubi6113r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6113r17Nondeg.conditions
      IntegrationNum1.rubi6113r17Nondeg.body IntegrationNum1.rubi6113r17Nondeg.result
      IntegrationNum1.rubi6113r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6113r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sinh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn Op1.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi6113r17Nondeg_holdsF_real : IntegrationNum1.rubi6113r17Nondeg.HoldsF .real :=
  rubi6113r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi6113r17Nondeg_holdsF_complex : IntegrationNum1.rubi6113r17Nondeg.HoldsF .complex :=
  rubi6113r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 6.1.13 #18: splitting into two integrals. -/
private theorem rubi6113r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi6113r18Nondeg.conditions
      IntegrationNum1.rubi6113r18Nondeg.body IntegrationNum1.rubi6113r18Nondeg.result
      IntegrationNum1.rubi6113r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi6113r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cosh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn Op1.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi6113r18Nondeg_holdsF_real : IntegrationNum1.rubi6113r18Nondeg.HoldsF .real :=
  rubi6113r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi6113r18Nondeg_holdsF_complex : IntegrationNum1.rubi6113r18Nondeg.HoldsF .complex :=
  rubi6113r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 6.3.11 #1: rewriting as another integral. -/
private theorem tanhRootSubst_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" Lp44HyperRules.tanhRootSubst.conditions
      Lp44HyperRules.tanhRootSubst.body Lp44HyperRules.tanhRootSubst.result
      Lp44HyperRules.tanhRootSubst.integrals Lp44HyperRules.tanhRootSubst.substs := by
  intro env hcs t hF
  simp [Lp44HyperRules.tanhRootSubst, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, ⟨hn2, ho1⟩, hi1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.tanh_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlg.root K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.tanh (c + d * x) :=
    ((chain (f := fun x => c + d * x) (fc.cosh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.tanh_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.tanh (c + d * x)) p :=
    (((chain (f := fun x => c + d * x) (tanh_d fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.tanh_eq] at *
  generalize P.pow (a + b * (I.fn Op1.sinh (c + d * P.pow t n) *
    (I.fn Op1.cosh (c + d * P.pow t n))⁻¹)) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * (sh1 * ch1⁻¹) = z3 at *
  field_simp

theorem tanhRootSubst_holdsF_real : Lp44HyperRules.tanhRootSubst.HoldsF .real :=
  tanhRootSubst_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem tanhRootSubst_holdsF_complex : Lp44HyperRules.tanhRootSubst.HoldsF .complex :=
  tanhRootSubst_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 6.3.11 #2: rewriting as another integral. -/
private theorem cothRootSubst_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" Lp44HyperRules.cothRootSubst.conditions
      Lp44HyperRules.cothRootSubst.body Lp44HyperRules.cothRootSubst.result
      Lp44HyperRules.cothRootSubst.integrals Lp44HyperRules.cothRootSubst.substs := by
  intro env hcs t hF
  simp [Lp44HyperRules.cothRootSubst, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, ⟨hn2, ho1⟩, hi1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.coth_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlg.root K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.coth (c + d * x) :=
    ((chain (f := fun x => c + d * x) (fc.sinh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.coth_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.coth (c + d * x)) p :=
    (((chain (f := fun x => c + d * x) (coth_d fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.coth_eq] at *
  generalize P.pow (a + b * (I.fn Op1.cosh (c + d * P.pow t n) *
    (I.fn Op1.sinh (c + d * P.pow t n))⁻¹)) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * (ch1 * sh1⁻¹) = z3 at *
  field_simp

theorem cothRootSubst_holdsF_real : Lp44HyperRules.cothRootSubst.HoldsF .real :=
  cothRootSubst_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem cothRootSubst_holdsF_complex : Lp44HyperRules.cothRootSubst.HoldsF .complex :=
  cothRootSubst_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 6.5.11 #1: rewriting as another integral. -/
private theorem sechRootSubst_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" Lp44HyperRules.sechRootSubst.conditions
      Lp44HyperRules.sechRootSubst.body Lp44HyperRules.sechRootSubst.result
      Lp44HyperRules.sechRootSubst.integrals Lp44HyperRules.sechRootSubst.substs := by
  intro env hcs t hF
  simp [Lp44HyperRules.sechRootSubst, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, ⟨hn2, ho1⟩, hi1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlg.root K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.sech (c + d * x) :=
    ((chain (f := fun x => c + d * x) (fc.cosh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.sech_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.sech (c + d * x)) p :=
    (((chain (f := fun x => c + d * x) (sech_d fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.sech_eq] at *
  generalize P.pow (a + b * (I.fn Op1.cosh (c + d * P.pow t n))⁻¹) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * ch1⁻¹ = z3 at *
  field_simp

theorem sechRootSubst_holdsF_real : Lp44HyperRules.sechRootSubst.HoldsF .real :=
  sechRootSubst_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem sechRootSubst_holdsF_complex : Lp44HyperRules.sechRootSubst.HoldsF .complex :=
  sechRootSubst_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 6.5.11 #2: rewriting as another integral. -/
private theorem cschRootSubst_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" Lp44HyperRules.cschRootSubst.conditions
      Lp44HyperRules.cschRootSubst.body Lp44HyperRules.cschRootSubst.result
      Lp44HyperRules.cschRootSubst.integrals Lp44HyperRules.cschRootSubst.substs := by
  intro env hcs t hF
  simp [Lp44HyperRules.cschRootSubst, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, ⟨hn2, ho1⟩, hi1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlg.root K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.csch (c + d * x) :=
    ((chain (f := fun x => c + d * x) (fc.sinh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.csch_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.csch (c + d * x)) p :=
    (((chain (f := fun x => c + d * x) (csch_d fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.csch_eq] at *
  generalize P.pow (a + b * (I.fn Op1.sinh (c + d * P.pow t n))⁻¹) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * sh1⁻¹ = z3 at *
  field_simp

theorem cschRootSubst_holdsF_real : Lp44HyperRules.cschRootSubst.HoldsF .real :=
  cschRootSubst_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem cschRootSubst_holdsF_complex : Lp44HyperRules.cschRootSubst.HoldsF .complex :=
  cschRootSubst_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.9 #55: rewriting as another integral. -/
private theorem mergeSinh_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Lp49HyperProducts.mergeSinh.conditions
      Lp49HyperProducts.mergeSinh.body Lp49HyperProducts.mergeSinh.result
      Lp49HyperProducts.mergeSinh.integrals := by
  intro env hcs t hF
  simp [Lp49HyperProducts.mergeSinh, Lp49HyperProducts.mkRule, Lp49HyperProducts.merged,
    Lp49HyperProducts.joined, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have he1 := hcs
  subst he1
  have hb20 := K.ne_zero _ _ hb2
  have hb40 := K.ne_zero _ _ hb4
  have hd1 : P.powDefined (I.fn Op1.sinh w) (p + q) := by
    have h := hb2
    exact (PowerAlg.combo K al (1) (1) (0) (p + q) h hb4 (by push_cast; ring)).1
  have hdh1 : I.fnDefined Op1.sinh w := fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb2w := al.ne_zero _ _ hb2
  have hb4w := al.ne_zero _ _ hb4
  have hp1 : P.pow (I.fn Op1.sinh w) (p + q) = P.pow (I.fn Op1.sinh w) p * P.pow (I.fn Op1.sinh w)
    q := by
    have h := (PowerAlg.combo K al (1) (1) (0) (p + q) hb2 hb4 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hb1 hb3 h1 hp1
  generalize P.pow (I.fn Op1.sinh w) (p + q) = W1 at *
  generalize P.pow (I.fn Op1.sinh w) p = W2 at *
  generalize P.pow (I.fn Op1.sinh w) q = W3 at *
  have hsc3 := fc.hsq w
  generalize I.fn Op1.sinh w = sh1 at *
  generalize I.fn Op1.cosh w = ch1 at *
  field_simp

theorem mergeSinh_holdsF_real : Lp49HyperProducts.mergeSinh.HoldsF .real :=
  mergeSinh_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem mergeSinh_holdsF_complex : Lp49HyperProducts.mergeSinh.HoldsF .complex :=
  mergeSinh_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

omit [CharZero 𝕜] in
/-- 6.7.9 #56: rewriting as another integral. -/
private theorem mergeCosh_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Lp49HyperProducts.mergeCosh.conditions
      Lp49HyperProducts.mergeCosh.body Lp49HyperProducts.mergeCosh.result
      Lp49HyperProducts.mergeCosh.integrals := by
  intro env hcs t hF
  simp [Lp49HyperProducts.mergeCosh, Lp49HyperProducts.mkRule, Lp49HyperProducts.merged,
    Lp49HyperProducts.joined, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have he1 := hcs
  subst he1
  have hb20 := K.ne_zero _ _ hb2
  have hb40 := K.ne_zero _ _ hb4
  have hd1 : P.powDefined (I.fn Op1.cosh w) (p + q) := by
    have h := hb2
    exact (PowerAlg.combo K al (1) (1) (0) (p + q) h hb4 (by push_cast; ring)).1
  have hdh1 : I.fnDefined Op1.cosh w := fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb2w := al.ne_zero _ _ hb2
  have hb4w := al.ne_zero _ _ hb4
  have hp1 : P.pow (I.fn Op1.cosh w) (p + q) = P.pow (I.fn Op1.cosh w) p * P.pow (I.fn Op1.cosh w)
    q := by
    have h := (PowerAlg.combo K al (1) (1) (0) (p + q) hb2 hb4 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hb1 hb3 h1 hp1
  generalize P.pow (I.fn Op1.cosh w) (p + q) = W1 at *
  generalize P.pow (I.fn Op1.cosh w) p = W2 at *
  generalize P.pow (I.fn Op1.cosh w) q = W3 at *
  have hsc3 := fc.hsq w
  generalize I.fn Op1.sinh w = sh1 at *
  generalize I.fn Op1.cosh w = ch1 at *
  field_simp

theorem mergeCosh_holdsF_real : Lp49HyperProducts.mergeCosh.HoldsF .real :=
  mergeCosh_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem mergeCosh_holdsF_complex : Lp49HyperProducts.mergeCosh.HoldsF .complex :=
  mergeCosh_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

omit [CharZero 𝕜] in
/-- With `e = 0` the result of 6.7.7 #7 divides by zero, while the integrand can be defined. -/
private theorem rubi677r7_fails (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (env : String → 𝕜)
    (hcs : ∀ c ∈ IntegrationRec155.rubi677r7.conditions, CondF I P env c) (he : env "e" = 0)
    (hF : ∀ᶠ v in 𝓝 (0 : 𝕜), DefinedF I P (Function.update env "x" v)
      IntegrationRec155.rubi677r7.body) :
    ¬AntiderivRecHoldsF I P "x" IntegrationRec155.rubi677r7.conditions
      IntegrationRec155.rubi677r7.body IntegrationRec155.rubi677r7.result
      IntegrationRec155.rubi677r7.integrals := by
  intro h
  have h0 : ¬P.powDefined (0 : 𝕜) (-1) := fun h => K.ne_zero _ _ h rfl
  have h1 := ((h env hcs 0 hF).2 (fun _ v => evalF I P (Function.update env "x" 0)
    (IntegrationRec155.rubi677r7.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [IntegrationRec155.rubi677r7, List.mem_singleton] at hi
      subst hi
      simpa [IntegrationRec155.rubi677r7] using (hasDerivAt_id' (0 : 𝕜)).const_mul
        _)).1.self_of_nhds
  simp [IntegrationRec155.rubi677r7, DefinedF, evalF, recEnv, he, h0] at h1

/-- 6.7.7 #7 fails at `F = 2`, `b = c = 1`, `d = 1`, `n = -3`, `a = e = 0`: the result divides by
`e`. -/
theorem rubi677r7_counterexample_holdsF_real : ¬IntegrationRec155.rubi677r7.HoldsF .real := by
  let env : String → ℝ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then -3 else 0
  refine rubi677r7_fails Interp.real PowerExt.real PowerCalc.real env ?_ (by simp [env]) ?_
  · have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [IntegrationRec155.rubi677r7, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℝ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨⟨i2, Or.inl (i2.imp fun _ h => h.1)⟩, Or.inl (i2.imp fun _ h => h.1)⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.real.powDefined 2 v := Or.inl two_pos
    have hz : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.2 one_pos).ne'
    have h3 := PowerCalc.real.int_defined _ (-3) hz
    push_cast at h3
    simp [IntegrationRec155.rubi677r7, DefinedF, evalF, env, Function.update, Interp.real]
    exact ⟨h2, h3⟩

/-- 6.7.7 #7 fails over `ℂ` at `F = 2`, `b = c = 1`, `d = 1`, `n = -3`, `a = e = 0`: the result
  divides by
`e`. -/
theorem rubi677r7_counterexample_holdsF_complex : ¬IntegrationRec155.rubi677r7.HoldsF .complex := by
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then -3 else 0
  refine rubi677r7_fails Interp.complex PowerExt.complex PowerCalc.complex env ?_ (by simp [env]) ?_
  · have hl : Complex.log 2 ≠ 0 := log_two_ne
    simp [IntegrationRec155.rubi677r7, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨⟨i2, Or.inl (i2.imp fun _ h => h.1)⟩, Or.inl (i2.imp fun _ h => h.1)⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hz : Complex.sinh 1 ≠ 0 := sinh_one_ne
    have h3 := PowerCalc.complex.int_defined _ (-3) hz
    push_cast at h3
    simp [IntegrationRec155.rubi677r7, DefinedF, evalF, env, Function.update, Interp.complex]
    exact ⟨h2, h3⟩

end OSR.Rubi.Section6
