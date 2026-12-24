module

public import OSR.Rubi.C4.S4_1_12.Stated3
public import OSR.Rubi.C4.S4_1_12.Stated5
public import OSR.Rubi.C8.S8_4.Lemmas
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.ErrorIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md)

The Fresnel integrals of a linear argument, and `CosIntegral[d x^n]`. -/

namespace OSR.Rubi.S4_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {GS GC Ci : 𝕜 → 𝕜} {DC : Set 𝕜}

/-- RUBI 4.1.12 #1 with the added condition, in any interpretation with these laws. -/
theorem rule1_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (Q : RootCalc I) (S : SignCalc
    I) (hS : IsFresnelS I GS) (hh : I.rootDefined (I.pi * 2⁻¹) 2 ∧ I.rootDefined (2 * I.pi⁻¹) 2 ∧
      I.root (I.pi * 2⁻¹) 2 * I.root (2 * I.pi⁻¹) 2 = 1) :
    AntiderivHoldsUnderF I P "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
        rule1_nondegenerate.result := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, hf, hd⟩ := hcs
  obtain ⟨hr, hr0⟩ := Q.pos _ hd
  have hr2 := Q.sq _ hr
  obtain ⟨h1, h2, h3⟩ := hh
  have hpi := S.pi_ne
  refine ⟨⟨⟨h1, hr, .inl ⟨hf, hr0⟩⟩, ⟨.inl hpi, h2⟩, hr⟩, ?_⟩
  have hz : (I.root (2 * I.pi⁻¹) 2 * I.root d 2 * (e + f * t)) ^ 2 =
      2 * I.pi⁻¹ * d * (e + f * t) ^ 2 := by
    rw [mul_pow, mul_pow, Q.sq _ h2, hr2]
  refine ((hS.comp ((hasDerivAt_add_mul e f t).const_mul _)).const_mul _).congr_deriv ?_
  rw [hz, show I.pi * 2⁻¹ * (2 * I.pi⁻¹ * d * (e + f * t) ^ 2) = d * (e + f * t) ^ 2 by field_simp]
  generalize I.root (I.pi * 2⁻¹) 2 = r1 at *
  generalize I.root (2 * I.pi⁻¹) 2 = r2 at *
  field_simp
  linear_combination I.sin (d * (e + f * t) ^ 2) * h3

/-- RUBI 4.1.12 #1 with the added condition, over ℝ. -/
theorem rule1_nondegenerate_v2fractional_real : CRule.HoldsFX rule1_nondegenerate.heads
    rule1_nondegenerate .real :=
  ⟨by simp [Supported, rule1_nondegenerate.heads, rule1.heads, Heads.fresnelS],
    fun E hE => rule1_nondegenerate_holdsF (PowerCalc.realWith E) (RootCalc.real E) (SignCalc.real
        E)
      (IsFresnelS.real (by simp [rule1_nondegenerate.heads, rule1.heads]) hE)
      (rootPiHalf_real E)⟩

/-- RUBI 4.1.12 #1 with the added condition, over ℂ. -/
theorem rule1_nondegenerate_v2fractional_complex : CRule.HoldsFX rule1_nondegenerate.heads
    rule1_nondegenerate .complex :=
  ⟨by simp [Supported, rule1_nondegenerate.heads, rule1.heads, Heads.fresnelS],
    fun E hE => rule1_nondegenerate_holdsF (PowerCalc.complexWith E) (RootCalc.complex E)
        (SignCalc.complex E)
      (IsFresnelS.complex (by simp [rule1_nondegenerate.heads, rule1.heads]) hE)
      (rootPiHalf_complex E)⟩

/-- RUBI 4.1.12 #2 with the added condition, in any interpretation with these laws. -/
theorem rule2_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (Q : RootCalc I) (S : SignCalc
    I) (hC : IsFresnelC I GC) (hh : I.rootDefined (I.pi * 2⁻¹) 2 ∧ I.rootDefined (2 * I.pi⁻¹) 2 ∧
      I.root (I.pi * 2⁻¹) 2 * I.root (2 * I.pi⁻¹) 2 = 1) :
    AntiderivHoldsUnderF I P "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
        rule2_nondegenerate.result := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hC.head,
    hC.dom, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, hf, hd⟩ := hcs
  obtain ⟨hr, hr0⟩ := Q.pos _ hd
  have hr2 := Q.sq _ hr
  obtain ⟨h1, h2, h3⟩ := hh
  have hpi := S.pi_ne
  refine ⟨⟨⟨h1, hr, .inl ⟨hf, hr0⟩⟩, ⟨.inl hpi, h2⟩, hr⟩, ?_⟩
  have hz : (I.root (2 * I.pi⁻¹) 2 * I.root d 2 * (e + f * t)) ^ 2 =
      2 * I.pi⁻¹ * d * (e + f * t) ^ 2 := by
    rw [mul_pow, mul_pow, Q.sq _ h2, hr2]
  refine ((hC.comp ((hasDerivAt_add_mul e f t).const_mul _)).const_mul _).congr_deriv ?_
  rw [hz, show I.pi * 2⁻¹ * (2 * I.pi⁻¹ * d * (e + f * t) ^ 2) = d * (e + f * t) ^ 2 by field_simp]
  generalize I.root (I.pi * 2⁻¹) 2 = r1 at *
  generalize I.root (2 * I.pi⁻¹) 2 = r2 at *
  field_simp
  linear_combination I.cos (d * (e + f * t) ^ 2) * h3

/-- RUBI 4.1.12 #2 with the added condition, over ℝ. -/
theorem rule2_nondegenerate_v2fractional_real : CRule.HoldsFX rule2_nondegenerate.heads
    rule2_nondegenerate .real :=
  ⟨by simp [Supported, rule2_nondegenerate.heads, rule2.heads, Heads.fresnelC],
    fun E hE => rule2_nondegenerate_holdsF (PowerCalc.realWith E) (RootCalc.real E) (SignCalc.real
        E)
      (IsFresnelC.real (by simp [rule2_nondegenerate.heads, rule2.heads]) hE)
      (rootPiHalf_real E)⟩

/-- RUBI 4.1.12 #2 with the added condition, over ℂ. -/
theorem rule2_nondegenerate_v2fractional_complex : CRule.HoldsFX rule2_nondegenerate.heads
    rule2_nondegenerate .complex :=
  ⟨by simp [Supported, rule2_nondegenerate.heads, rule2.heads, Heads.fresnelC],
    fun E hE => rule2_nondegenerate_holdsF (PowerCalc.complexWith E) (RootCalc.complex E)
        (SignCalc.complex E)
      (IsFresnelC.complex (by simp [rule2_nondegenerate.heads, rule2.heads]) hE)
      (rootPiHalf_complex E)⟩

/-- RUBI 4.1.12 #24 with the added condition, in any interpretation with these laws. -/
theorem rule26_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (T : PosPow I P) (ci :
    IntegralCalc I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDC : ∀ z, I.lt 0 z → z ∈ DC) :
    AntiderivHoldsUnderF I P "x" rule26_nondegenerate.conditions rule26_nondegenerate.body
        rule26_nondegenerate.result := by
  intro env hcs t hF
  simp [rule26_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ci.head,
    ci.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  have hn : n ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have ht := K.ne_zero _ _ hp.self_of_nhds
  have hw : ∀ᶠ x in 𝓝 t, I.lt 0 (d * P.pow x n) :=
    hp.mono fun x h => T.mul _ _ ‹_› (T.even _ _ ‹_› h)
  have hD : ∀ᶠ x in 𝓝 t, d * P.pow x n ∈ DC := hw.mono fun x h => hDC _ h
  refine ⟨by from_hyps, ?_⟩
  obtain ⟨G', hG, hG'⟩ := ci.deriv _ hD.self_of_nhds
  refine ((hG.comp t ((K.hasDerivAt_var hp.self_of_nhds).const_mul d)).mul_const n⁻¹).congr_deriv ?_
  rw [← hG']
  field_simp

/-- RUBI 4.1.12 #24 with the added condition, over ℝ. -/
theorem rule26_nondegenerate_v2fractional_real : CRule.HoldsFX rule26_nondegenerate.heads
    rule26_nondegenerate .real :=
  ⟨by simp [Supported, rule26_nondegenerate.heads, rule26.heads, Heads.cosIntegral],
    fun E hE => rule26_nondegenerate_holdsF (PowerCalc.realWith E) (PosPow.real E)
      (S8_4.cosIntegralCalc_real (hE.single (by simp [rule26_nondegenerate.heads, rule26.heads])))
      (fun _ h => h)⟩

end

end OSR.Rubi.S4_1_12
