module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_4List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_4List

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #101: splitting into two integrals. -/
theorem rubi1214r101_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule101.conditions
      listRule101.body listRule101.result
      listRule101.integrals := by
  intro env hcs t hF
  simp [listRule101, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, -, -, hl1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (n + (-1)) = P.pow (f + g * t) n / (f + g * t) ^ 1 := by
    rw [K.pow_shift hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (f + g * t) (n + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (f + g * t) n = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : c * d ^ 2 + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem listRule101_fractional_real : listRule101.HoldsF .real :=
  rubi1214r101_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem listRule101_fractional_complex : listRule101.HoldsF .complex :=
  rubi1214r101_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.2.1.4 #105: rewriting as the same integral. -/
theorem rubi1214r105_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule105.conditions
      listRule105.body listRule105.result
      listRule105.integrals := by
  intro env hcs t hF
  simp [listRule105, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule105_fractional_real : listRule105.HoldsF .real :=
  rubi1214r105_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule105_fractional_complex : listRule105.HoldsF .complex :=
  rubi1214r105_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #106: rewriting as the same integral. -/
theorem rubi1214r106_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule106.conditions
      listRule106.body listRule106.result
      listRule106.integrals := by
  intro env hcs t hF
  simp [listRule106, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule106_fractional_real : listRule106.HoldsF .real :=
  rubi1214r106_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule106_fractional_complex : listRule106.HoldsF .complex :=
  rubi1214r106_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #108: rewriting as the same integral. -/
theorem rubi1214r108_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule108.conditions
      listRule108.body listRule108.result
      listRule108.integrals := by
  intro env hcs t hF
  simp [listRule108, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule108_fractional_real : listRule108.HoldsF .real :=
  rubi1214r108_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule108_fractional_complex : listRule108.HoldsF .complex :=
  rubi1214r108_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #109: rewriting as the same integral. -/
theorem rubi1214r109_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule109.conditions
      listRule109.body listRule109.result
      listRule109.integrals := by
  intro env hcs t hF
  simp [listRule109, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule109_fractional_real : listRule109.HoldsF .real :=
  rubi1214r109_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule109_fractional_complex : listRule109.HoldsF .complex :=
  rubi1214r109_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.1.4 #102: splitting off a square root from a half-integer power. -/
theorem listRule102_fractional_real : listRule102.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule102.conditions
    listRule102.body listRule102.result
      listRule102.integrals
  intro env hcs t hF
  simp [listRule102, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2, h3⟩ := hF
  obtain ⟨-, -, -, hi⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < f + g * x := h1.mono fun x h => Toolkit.pos_of_half_integer_power hi h
  have hn := h3.mono fun x h => mul_ne_zero_iff.1 (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h)
  refine ⟨⟨⟨⟨hu.mono fun x h => h.le, h2⟩, ?_⟩, hu.mono fun x h => Or.inl h,
    hn.mono fun x h => Or.inl h.1⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [hu, hn] with x h h'
    exact Or.inl ⟨(Real.sqrt_pos.2 h).ne', h'.2⟩
  have u0 := hu.self_of_nhds
  have s0 := (Real.sqrt_pos.2 u0).ne'
  obtain ⟨n1, n2⟩ := hn.self_of_nhds
  rw [Toolkit.real_pow_add_half n u0]
  field_simp

/-- 1.2.1.4 #103: splitting off a square root from a half-integer power. -/
theorem listRule103_fractional_real : listRule103.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule103.conditions
    listRule103.body listRule103.result
      listRule103.integrals
  intro env hcs t hF
  simp [listRule103, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2, h3⟩ := hF
  obtain ⟨-, -, hi⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < f + g * x := h1.mono fun x h => Toolkit.pos_of_half_integer_power hi h
  have hn := h3.mono fun x h => mul_ne_zero_iff.1 (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h)
  refine ⟨⟨⟨⟨hu.mono fun x h => h.le, h2⟩, ?_⟩, hu.mono fun x h => Or.inl h,
    hn.mono fun x h => Or.inl h.1⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [hu, hn] with x h h'
    exact Or.inl ⟨(Real.sqrt_pos.2 h).ne', h'.2⟩
  have u0 := hu.self_of_nhds
  have s0 := (Real.sqrt_pos.2 u0).ne'
  obtain ⟨n1, n2⟩ := hn.self_of_nhds
  rw [Toolkit.real_pow_add_half n u0]
  field_simp

end

end OSR.Rubi.S1_2_1_4List
