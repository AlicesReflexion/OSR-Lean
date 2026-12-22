module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.2.3 #16 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule12_fractional_counterexample_real : ¬rule12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule12 h (by simp [rule12, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [rule12])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule12, h0, h0.ne', pow_pos h0 2])
  real_defined [rule12] at hΦ

/-- 1.2.2.3 #63 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule16_fractional_counterexample_real : ¬rule16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule16 h (by simp [rule16, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [rule16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule16, h0, h0.ne', pow_pos h0 2])
  real_defined [rule16] at hΦ

/-- 1.2.2.3 #15 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule11_fractional_counterexample_real : ¬rule11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule11 h (by simp [rule11, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [rule11])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule11, h0, h0.ne', pow_pos h0 2])
  real_defined [rule11] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.2.2.3 #2 fails over `ℝ` at `c = 0`, `p = -1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule2_fractional_counterexample_real : ¬rule2.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    rule2 h
    (fun s => if s = "c" then 0 else if s = "p" then -1 / 2 else 1)
    (by real_defined [rule2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule2, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
  real_defined [rule2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational] at hΦ

/-- 1.2.2.3 #3 fails over `ℝ` at `c = 0`, `p = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule3_fractional_counterexample_real : ¬rule3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule3 h (by simp [rule3, List.lookup])
    (fun s => if s = "c" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [rule3, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule3, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
  real_defined [rule3, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

/-- 1.2.2.3 #1 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule1_fractional_counterexample_real : ¬rule1.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined rule1 h
    (by simp [rule1, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [rule1, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational, Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule1, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational, Toolkit.real_toInt_fractions_ne,
        Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values])
  real_defined [rule1, substAtF, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational,
    Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.3 #11: rewriting as the same integral. -/
theorem rubi1223r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rubi1223r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rubi1223r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #12: rewriting as the same integral. -/
theorem rubi1223r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      rule6.body rule6.result
      rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule6_fractional_real : rule6.HoldsF .real :=
  rubi1223r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  rubi1223r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #17: rewriting as the same integral. -/
theorem rubi1223r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions
      rule22.body rule22.result
      rule22.integrals := by
  intro env hcs t hF
  simp [rule22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule22_fractional_real : rule22.HoldsF .real :=
  rubi1223r17_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  rubi1223r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #18: rewriting as the same integral. -/
theorem rubi1223r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule23.conditions
      rule23.body rule23.result
      rule23.integrals := by
  intro env hcs t hF
  simp [rule23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule23_fractional_real : rule23.HoldsF .real :=
  rubi1223r18_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule23_fractional_complex : rule23.HoldsF .complex :=
  rubi1223r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #19: splitting into two integrals. -/
theorem rubi1223r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule24.conditions
      rule24.body rule24.result
      rule24.integrals := by
  intro env hcs t hF
  simp [rule24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule24_fractional_real : rule24.HoldsF .real :=
  rubi1223r19_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule24_fractional_complex : rule24.HoldsF .complex :=
  rubi1223r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.2.2.3 #20: splitting into two integrals. -/
theorem rubi1223r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule25.conditions
      rule25.body rule25.result
      rule25.integrals := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule25_fractional_real : rule25.HoldsF .real :=
  rubi1223r20_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule25_fractional_complex : rule25.HoldsF .complex :=
  rubi1223r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #60: factoring the quartic over `ℝ`. -/
theorem rule13_fractional_real : rule13.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule13.conditions
    rule13.body rule13.result
      rule13.integrals
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  have h1 := hF
  obtain ⟨-, hE, hl, -⟩ := hcs
  obtain ⟨he, hc, hr⟩ : (¬e = 0 ∨ (0 < e ∨ e ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) ∧
      (¬c = 0 ∨ (0 < c ∨ c ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) ∧ 0 ≤ 2 * d * e⁻¹ + -(b * c⁻¹) := by
    rcases hl with ⟨⟨h, h'⟩, h3⟩ | ⟨⟨h, h'⟩, h3 | h3⟩
    · exact ⟨h, h', h3.le⟩
    · exact ⟨h, h', h3.le⟩
    · exact ⟨h, h', h3.ge⟩
  have hQ : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 + c * x ^ 4 ≠ 0 := h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have e0 : e ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id he
  have c0 : c ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id hc
  have q2 := Real.sq_sqrt hr
  generalize √(2 * d * e⁻¹ + -(b * c⁻¹)) = q at *
  have hf : ∀ x : ℝ, a + b * x ^ 2 + c * x ^ 4 = c * ((d * e⁻¹ + q * x + x ^ 2) *
    (d * e⁻¹ + -(q * x) + x ^ 2)) := by
    intro x
    have ha : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [ha]
    linear_combination (c * x ^ 2) * q2 - (b * x ^ 2) * mul_inv_cancel₀ c0
  have hAB : ∀ᶠ x in 𝓝 t, d * e⁻¹ + q * x + x ^ 2 ≠ 0 ∧ d * e⁻¹ + -(q * x) + x ^ 2 ≠ 0 := by
    filter_upwards [hQ] with x h
    rw [hf] at h
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul h)
  refine ⟨⟨⟨⟨Or.inl e0, ⟨Or.inl e0, Or.inl c0⟩, hr⟩, hAB.mono fun x h => Or.inl h.1⟩,
    ⟨Or.inl e0, ⟨Or.inl e0, Or.inl c0⟩, hr⟩, hAB.mono fun x h => Or.inl h.2⟩,
    fun Φ i1 i2 => ⟨Or.inl c0, ?_⟩⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  obtain ⟨A0, B0⟩ := hAB.self_of_nhds
  rw [hf]
  have hk : d + e * t ^ 2 = e * ((d * e⁻¹ + q * t + t ^ 2) + (d * e⁻¹ + -(q * t) + t ^ 2)) / (2) :=
    by
    field_simp
    ring
  rw [hk]
  generalize d * e⁻¹ + q * t + t ^ 2 = A at *
  generalize d * e⁻¹ + -(q * t) + t ^ 2 = B at *
  field_simp
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- If a rule holds, its new integrands are defined at `1` when its integrand is defined near
`1`. -/
theorem rec_integral_defined {I : Interp ℝ} {P : PowerExt I} (r : CRule)
    (h : AntiderivRecHoldsF I P r.x r.conditions r.body r.result r.integrals) (env : String → ℝ)
    (hcs : ∀ c ∈ r.conditions, CondF I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      DefinedF I P (Function.update env r.x v) r.body) :
    ∀ i ∈ r.integrals, DefinedF I P (Function.update env r.x 1) i.2 :=
  fun i hi => ((h env hcs 1 (near_one hF)).1 i hi).self_of_nhds

/-- 1.2.2.3 #62 fails over `ℝ` at `c = 0` and `e = 0`, with `1` for every other parameter: the
  integrand is
defined near `x = 1`, and the new integrand divides by zero. -/
theorem rule15_fractional_counterexample_real : ¬rule15.HoldsF .real := by
  intro h
  have r1 : Interp.real.root 1 2 = 1 := root_sq (by norm_num) (by norm_num)
  have r2 : Interp.real.root (1 / 16) 2 = 1 / 4 := root_sq (by norm_num) (by norm_num)
  have hΦ := rec_integral_defined rule15 h
    (fun s => if s = "c" then 0 else if s = "e" then 0 else 1)
    (by simp [rule15, CondF, DefinedF, evalF, real_lt, real_pow,
      real_powDefined])
    (fun v h1 h2 => by
      obtain ⟨h0, k1, k2, k3, k4⟩ := pow_bounds h1 h2
      have h3 : 0 < 1 + v ^ 2 := by positivity
      simp [rule15, DefinedF, evalF, Toolkit.real_pow_four, real_pow, h3.ne', h0.ne'])
  simp [rule15, DefinedF, evalF, real_rootDefined, real_powDefined,
    real_pow, r1] at hΦ

/-- 1.2.2.3 #65 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand divides by zero. -/
theorem rule18_fractional_counterexample_real : ¬rule18.HoldsF .real := by
  intro h
  have r1 : Interp.real.root 1 2 = 1 := root_sq (by norm_num) (by norm_num)
  have r2 : Interp.real.root (1 / 16) 2 = 1 / 4 := root_sq (by norm_num) (by norm_num)
  have hΦ := rec_integral_defined rule18 h
    (fun s => if s = "c" then 0 else 1)
    (by simp [rule18, CondF, DefinedF, evalF, real_lt, real_pow,
      real_powDefined])
    (fun v h1 h2 => by
      obtain ⟨h0, k1, k2, k3, k4⟩ := pow_bounds h1 h2
      have h3 : 0 < 1 + v ^ 2 := by positivity
      simp [rule18, DefinedF, evalF, Toolkit.real_pow_four, real_pow, h3.ne', h0.ne'])
  simp [rule18, DefinedF, evalF, real_rootDefined, real_powDefined,
    real_pow, r1] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #61: factoring `a + c x⁴` over `ℝ`. -/
theorem rule14_fractional_real : rule14.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule14.conditions
    rule14.body rule14.result
      rule14.integrals
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  have h1 := hF
  obtain ⟨hE, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hl
  have hr : 0 < 2 * d * e⁻¹ := by
    have h := mul_pos_iff.1 (hl)
    have : 2 * d * e⁻¹ = 2 * (d * e) * (e⁻¹) ^ 2 := by
      field_simp
    rw [this]
    have : 0 < (e⁻¹) ^ 2 := by positivity
    have : 0 < d * e := by linarith
    positivity
  have q0 := (Real.sqrt_pos.2 hr).ne'
  have q2 := Real.sq_sqrt hr.le
  have hr' := hr.le
  generalize √(2 * d * e⁻¹) = q at *
  have hf : ∀ x : ℝ, a + c * x ^ 4 = c * ((d * e⁻¹ + q * x + x ^ 2) * (d * e⁻¹ + -(q * x) + x ^ 2)) := by
    intro x
    have ha : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [ha]
    linear_combination (c * x ^ 2) * q2
  simp only [hf] at hQ
  have c0 : c ≠ 0 := left_ne_zero_of_mul hQ.self_of_nhds
  have hA := hQ.mono fun x h => left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have hB := hQ.mono fun x h => right_ne_zero_of_mul (right_ne_zero_of_mul h)
  refine ⟨⟨⟨⟨Or.inl e0, hr'⟩, hA.mono fun x h => Or.inl h⟩, ⟨Or.inl e0, hr'⟩,
    hB.mono fun x h => Or.inl h⟩, fun Φ i1 i2 => ⟨Or.inl c0, ?_⟩⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  have A0 := hA.self_of_nhds
  have B0 := hB.self_of_nhds
  rw [hf]
  have hde : d + e * t ^ 2 = e * (d * e⁻¹ + t ^ 2) := by field_simp
  have hk : d * e⁻¹ + t ^ 2 = ((d * e⁻¹ + q * t + t ^ 2) + (d * e⁻¹ + -(q * t) + t ^ 2)) / 2 := by
    ring
  rw [hde, hk]
  generalize d * e⁻¹ + q * t + t ^ 2 = A at *
  generalize d * e⁻¹ + -(q * t) + t ^ 2 = B at *
  field_simp
  ring

/-- 1.2.2.3 #64: factoring `a + c x⁴` over `ℝ`. -/
theorem rule17_fractional_real : rule17.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule17.conditions
    rule17.body rule17.result
      rule17.integrals
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  have h1 := hF
  obtain ⟨hE, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hl
  have hr : 0 < -(2 * d * e⁻¹) := by
    have h := mul_pos_iff.1 ((by linarith : 0 < -d * e))
    have : -(2 * d * e⁻¹) = 2 * (-d * e) * (e⁻¹) ^ 2 := by
      field_simp
    rw [this]
    have : 0 < (e⁻¹) ^ 2 := by positivity
    have : 0 < -d * e := by linarith
    positivity
  have q0 := (Real.sqrt_pos.2 hr).ne'
  have q2 := Real.sq_sqrt hr.le
  have hr' := hr.le
  generalize √(-(2 * d * e⁻¹)) = q at *
  have hf : ∀ x : ℝ, a + c * x ^ 4 = c * ((d * e⁻¹ + q * x + -x ^ 2) *
    (d * e⁻¹ + -(q * x) + -x ^ 2)) := by
    intro x
    have ha : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [ha]
    linear_combination (c * x ^ 2) * q2
  simp only [hf] at hQ
  have c0 : c ≠ 0 := left_ne_zero_of_mul hQ.self_of_nhds
  have hA := hQ.mono fun x h => left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have hB := hQ.mono fun x h => right_ne_zero_of_mul (right_ne_zero_of_mul h)
  refine ⟨⟨⟨⟨Or.inl e0, hr'⟩, hA.mono fun x h => Or.inl h⟩, ⟨Or.inl e0, hr'⟩,
    hB.mono fun x h => Or.inl h⟩, fun Φ i1 i2 => ⟨⟨⟨Or.inl e0, hr'⟩, Or.inl ⟨c0, q0⟩⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  have A0 := hA.self_of_nhds
  have B0 := hB.self_of_nhds
  rw [hf]
  have hde : d + e * t ^ 2 = e * (d * e⁻¹ + t ^ 2) := by field_simp
  have hk : d * e⁻¹ + t ^ 2 = ((q + -(2 * t)) * (d * e⁻¹ + -(q * t) + -t ^ 2) + (q + 2 * t) *
    (d * e⁻¹ + q * t + -t ^ 2)) / (2 * q) := by
    field_simp
    ring
  rw [hde, hk]
  generalize d * e⁻¹ + q * t + -t ^ 2 = A at *
  generalize d * e⁻¹ + -(q * t) + -t ^ 2 = B at *
  field_simp

/-- 1.2.2.3 #66: partial fractions in `x²`. -/
theorem rule19_fractional_real : rule19.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule19.conditions
    rule19.body rule19.result
      rule19.integrals
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  have h1 := hF
  obtain ⟨-, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have q0 := (Real.sqrt_pos.2 hl).ne'
  have q2 := Real.sq_sqrt hl.le
  have hl' := hl.le
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at hl
  generalize √(-(a * c)) = q at *
  have hf : ∀ x : ℝ, c * (a + c * x ^ 4) = (-q + c * x ^ 2) * (q + c * x ^ 2) := by
    intro x
    linear_combination q2
  have hA : ∀ᶠ x in 𝓝 t, -q + c * x ^ 2 ≠ 0 ∧ q + c * x ^ 2 ≠ 0 := by
    filter_upwards [hQ] with x h
    exact mul_ne_zero_iff.1 (by rw [← hf]; exact mul_ne_zero c0 h)
  refine ⟨⟨⟨hl', hA.mono fun x h => Or.inl h.1⟩, hl', hA.mono fun x h => Or.inl h.2⟩,
    fun Φ i1 i2 => ⟨⟨hl', Or.inl q0⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  obtain ⟨A0, B0⟩ := hA.self_of_nhds
  have Q0 := hQ.self_of_nhds
  have e1 : (a + c * t ^ 4)⁻¹ = c * ((-q + c * t ^ 2) * (q + c * t ^ 2))⁻¹ := by
    rw [← hf]
    field_simp
  rw [e1]
  field_simp
  ring

/-- 1.2.2.3 #67: the integrand is a combination of the two integrands. -/
theorem rule20_fractional_real : rule20.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule20.conditions
    rule20.body rule20.result
      rule20.integrals
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  have h1 := hF
  obtain ⟨-, -, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have hr : 0 < a * c := by linarith
  have q2 := Real.sq_sqrt hr.le
  have hr' := hr.le
  have a0 := left_ne_zero_of_mul hr.ne'
  have c0 := right_ne_zero_of_mul hr.ne'
  refine ⟨⟨hr', h1⟩, fun Φ i1 i2 => ⟨⟨hr', Or.inl ⟨a0, c0⟩⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  have Q0 := hQ.self_of_nhds
  generalize √(a * c) = q at *
  generalize a + c * t ^ 4 = Q at *
  field_simp
  linear_combination (2 * d) * q2

end

end OSR.Rubi.S1_2_2_3
