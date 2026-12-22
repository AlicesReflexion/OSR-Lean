module

public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_5_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSRTest.Calculus
public import OSR.Toolkit.ReciprocalSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_5_1

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.5.1 #2: rewriting as another integral. -/
theorem rubi751r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals := by
  intro env _ t hF
  simp [rule2, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbn := ic.arcsinh_near (r := fun x => 1 + (c ^ 2 * x ^ 2)⁻¹) hbb (fun x => by ring)
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c ^ 2 * x ^ 2)⁻¹) 2 := hbbn.1
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne hbbr4.self_of_nhds (K.ne_of_closed_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_of_closed_neg_one hbbs4.self_of_nhds
  have hg1 : ¬c = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ P.powDefined (c ^ 2 * x ^ 2) (-1) := by
    filter_upwards [hba, hbb, hbbr4, hbbs4] with x hba hbb hbbr4 hbbs4
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbs40 := K.ne_of_closed_neg_one hbbs4
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (x * I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr4, hbbs4] with x hba hbb hbbr4 hbbs4
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbs40 := K.ne_of_closed_neg_one hbbs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (chain (f := fun v => (c * v)⁻¹)
    (ic.arcsinh_at (r := 1 + (c ^ 2 * t ^ 2)⁻¹) hbb.self_of_nhds (by ring))
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind)))).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbbr4 hbbs4 h1
  generalize I.root (1 + (c ^ 2 * t ^ 2)⁻¹) 2 = z1 at *
  generalize I.fn Op1.arcsinh ((c * t)⁻¹) = z2 at *
  field_simp
  grind

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rubi751r2_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rubi751r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.5.1 #8: lowering `m` by 1. -/
theorem rubi751r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule8.conditions
      rule8.body rule8.result
      rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbcn := ic.arcsinh_near (r := fun x => 1 + (c ^ 2 * x ^ 2)⁻¹) hbc (fun x => by ring)
  have hbcr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c ^ 2 * x ^ 2)⁻¹) 2 := hbcn.1
  have hbcs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbcr52 := ic.root_sq _ hbcr5.self_of_nhds
  have hbcs5u0 := ic.radicand_ne hbcr5.self_of_nhds (K.ne_of_closed_neg_one hbcs5.self_of_nhds)
  have hbcs50 := K.ne_of_closed_neg_one hbcs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬c = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ P.powDefined (c ^ 2 * x ^ 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbcr5, hbcs5] with x hba hbb hbc hbcr5 hbcs5
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbcs50 := K.ne_of_closed_neg_one hbcs5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbcr5, hbcs5] with x hba hbb hbc hbcr5 hbcs5
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbcs50 := K.ne_of_closed_neg_one hbcs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((chain (f := fun v => (c * v)⁻¹)
    (ic.arcsinh_at (r := 1 + (c ^ 2 * t ^ 2)⁻¹) hbc.self_of_nhds (by ring))
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbcr5 hbcs5 hd1 hd2 h1 hp1 hp2
  generalize I.root (1 + (c ^ 2 * t ^ 2)⁻¹) 2 = z1 at *
  generalize I.fn Op1.arcsinh ((c * t)⁻¹) = z2 at *
  generalize P.pow (d * t) (m + (-1)) = W1 at *
  generalize P.pow (d * t) (m + 1) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule8_fractional_real : rule8.HoldsF .real :=
  rubi751r8_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  rubi751r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule5_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule5.x rule5.conditions rule5.body rule5.result
      rule5.integrals rule5.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_inv (by decide) hd; ⟨hv, .mul_left (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.inv_mul K)))) (.inv_one K hv)⟩

theorem rule5_fractional_real : CRule.HoldsF rule5 .real :=
  rule5_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule5_fractional_complex : CRule.HoldsF rule5 .complex :=
  rule5_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

theorem rule6_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule6.x rule6.conditions rule6.body rule6.result
      rule6.integrals rule6.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_inv (by decide) hd; ⟨hv, .mul_left (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.inv_mul K)))) (.inv_one K hv)⟩

theorem rule6_fractional_real : CRule.HoldsF rule6 .real :=
  rule6_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule6_fractional_complex : CRule.HoldsF rule6 .complex :=
  rule6_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

end

end OSR.Rubi.S7_5_1
