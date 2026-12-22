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
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 3 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := 1 * 4⁻¹) (r := (P.pow (b * x ^ 2 + c
      * x ^ 4) (3 * 4⁻¹))⁻¹ * (b * x ^ 2 + c * x ^ 4)) (-1) 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := 1 * 4⁻¹ + -1) (r := (P.pow (b
      * x ^ 2 + c * x ^ 4) (3 * 4⁻¹))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5)
      (by linear_combination (x * (b + c * x ^ 2)) * h)
  have hn2 : x ^ 2 ≠ 0 := by
    rw [show x ^ 2 = x ^ 2 by ring]
    exact pow_ne_zero _ hn1
  have hn3 : b * c * x ≠ 0 := by
    rw [show b * c * x = b * c * x by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn1)
  refine ⟨⟨Or.inr hp1.1, hn2⟩, ⟨⟨Or.inr hp1.1, hn3⟩, H4⟩, ?_⟩
  generalize P.pow (b * x ^ 2 + c * x ^ 4) (3 * 4⁻¹) = X1 at *
  field_simp
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_reduction Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_reduction Laws.complex

theorem rule3_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.reduction (derivative% rule3) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  have hp1 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (b * x ^ 2 + c
      * x ^ 4) p * (b * x ^ 2 + c * x ^ 4)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (b * x ^ 2 + c
      * x ^ 4) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF)
      (by linear_combination (x * (b + c * x ^ 2)) * h)
  have hn2 : c * (4 * p + 3) * x ≠ 0 := by
    rw [show c * (4 * p + 3) * x = c * x * (4 * p + 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (hn1)) (H1)
  refine ⟨hF, ⟨⟨hp1.1, hn2⟩, mul_ne_zero (H6) (H1)⟩, ?_⟩
  generalize P.pow (b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize eD1 : 4 * p + 3 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_reduction Laws.real

theorem rule3_fractional_complex : rule3.HoldsF .complex := rule3_reduction Laws.complex

end

end OSR.Rubi.S1_2_2_3
