module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ReciprocalSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.2 #37: raising `4⁻¹` by 1. -/
theorem rubi1132r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule55.conditions
      rule55.body rule55.result
      rule55.integrals := by
  intro env hcs t hF
  simp [rule55, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.noInt_4 I, Toolkit.noInt_5_4 I, false_or] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) (5 * 4⁻¹) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 4) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have := (PowerAlg.combo K al (1) (0) (1) (5 * 4⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬P.pow (a + b * x ^ 4) 4⁻¹ = 0 ∨ P.powDefined
    (x * P.pow (a + b * x ^ 4) (4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 4)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_inv
    (by grind)).fun_neg).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 4) (5 * 4⁻¹) = P.pow (a + b * t ^ 4) (4⁻¹) * (a + b * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 4) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 4) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 4 = z1 at *
  have hbba_t : t ≠ 0 := by
    rintro rfl
    simp at hbba0
  field_simp
  subst hz1
  grind

theorem rule55_fractional_real : rule55.HoldsF .real :=
  rubi1132r37_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule55_fractional_complex : rule55.HoldsF .complex :=
  rubi1132r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule73_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule73.x rule73.conditions rule73.body rule73.result
      rule73.integrals rule73.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .swap' (.inv_pow K A
    R hv) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var rfl) (by decide))⟩

theorem rule73_fractional_real : CRule.HoldsF rule73 .real :=
  rule73_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule73_fractional_complex : CRule.HoldsF rule73 .complex :=
  rule73_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

theorem rule74_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule74.x rule74.conditions rule74.body rule74.result
      rule74.integrals rule74.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .assoc (.swap'
    (.inv_pow K A R hv) (.app2 _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var
    rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var rfl) (by
    decide))))⟩

theorem rule74_fractional_real : CRule.HoldsF rule74 .real :=
  rule74_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule74_fractional_complex : CRule.HoldsF rule74 .complex :=
  rule74_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

end

end OSR.Rubi.S1_1_3_2
