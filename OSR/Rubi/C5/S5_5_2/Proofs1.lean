module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C5.S5_5.Lemmas
public import OSR.Rubi.C5.S5_5_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.InverseTrigonometric
public import OSRTest.Calculus
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.AffineSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_5_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.5.2 #5: rewriting as the same integral. -/
theorem rubi552r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rubi552r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rubi552r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.2 #6: rewriting as the same integral. -/
theorem rubi552r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      rule6.body rule6.result
      rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule6_fractional_real : rule6.HoldsF .real :=
  rubi552r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  rubi552r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.2 #13: rewriting as the same integral. -/
theorem rubi552r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result
      rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule13_fractional_real : rule13.HoldsF .real :=
  rubi552r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  rubi552r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.2 #14: rewriting as the same integral. -/
theorem rubi552r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions
      rule14.body rule14.result
      rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule14_fractional_real : rule14.HoldsF .real :=
  rubi552r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  rubi552r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 5.5.2 #15: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rule15_fractional_real : rule15.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule15.conditions
    rule15.body rule15.result
      rule15.integrals
  intro env hcs t hF
  simp [rule15, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arccos_eq, S5_5.acosD_r] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

/-- 5.5.2 #16: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rule16_fractional_real : rule16.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule16.conditions
    rule16.body rule16.result
      rule16.integrals
  intro env hcs t hF
  simp [rule16, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arcsin_eq, S5_5.asinD_r] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule3_fractional_real : CRule.HoldsF rule3 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rule3_fractional_complex : CRule.HoldsF rule3 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rule4_fractional_real : CRule.HoldsF rule4 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rule4_fractional_complex : CRule.HoldsF rule4 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule7_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule7.x rule7.conditions rule7.body rule7.result
      rule7.integrals rule7.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear_div K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .linear_self (.int _) (by decide))))) (.var rfl) (by decide))

theorem rule7_fractional_real : CRule.HoldsF rule7 .real :=
  rule7_substF PowerCalc.real PowerAlg.real

theorem rule7_fractional_complex : CRule.HoldsF rule7 .complex :=
  rule7_substF PowerCalc.complex PowerAlg.complex

theorem rule8_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule8.x rule8.conditions rule8.body rule8.result
      rule8.integrals rule8.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear_div K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .linear_self (.int _) (by decide))))) (.var rfl) (by decide))

theorem rule8_fractional_real : CRule.HoldsF rule8 .real :=
  rule8_substF PowerCalc.real PowerAlg.real

theorem rule8_fractional_complex : CRule.HoldsF rule8 .complex :=
  rule8_substF PowerCalc.complex PowerAlg.complex

theorem rule11_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule11.x rule11.conditions rule11.body rule11.result
      rule11.integrals rule11.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 6) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear K hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .linear_self (.int _) (by decide))))) (.var rfl) (by
    decide))

theorem rule11_fractional_real : CRule.HoldsF rule11 .real :=
  rule11_substF PowerCalc.real PowerAlg.real

theorem rule11_fractional_complex : CRule.HoldsF rule11 .complex :=
  rule11_substF PowerCalc.complex PowerAlg.complex

theorem rule12_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule12.x rule12.conditions rule12.body rule12.result
      rule12.integrals rule12.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 6) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear K hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .linear_self (.int _) (by decide))))) (.var rfl) (by
    decide))

theorem rule12_fractional_real : CRule.HoldsF rule12 .real :=
  rule12_substF PowerCalc.real PowerAlg.real

theorem rule12_fractional_complex : CRule.HoldsF rule12 .complex :=
  rule12_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S5_5_2
