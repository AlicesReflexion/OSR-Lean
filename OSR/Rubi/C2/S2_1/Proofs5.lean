module

public import OSR.Rubi.C2.S2_1.Stated3
public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.IncompleteGammaPowers
public import OSR.Toolkit.LawsWithHeads
public import OSR.Rubi.C8.S8_6.Lemmas
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.ElementaryDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 2.1: proofs (core v2 layout, docs/core-v2.md)

Exponentials times a power of a linear term: `ExpIntegralEi` and the incomplete gamma function. -/

namespace OSR.Rubi.S2_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Ei : 𝕜 → 𝕜} {DE : Set 𝕜} {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜}

/-- RUBI 2.1 #4 with the added condition, in any interpretation with these laws. -/
theorem rule5_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I
    P) (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : S8_6.IncompleteGammaPow I P Γ₂ DG)
    (hDG : ∀ k : ℤ, I.lt 0 (k : 𝕜) → ∀ z, z ∈ DG k) :
    AntiderivHoldsUnderF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
        rule5_nondegenerate.result := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "F" = F, env "g" = g, env "e" = e, env "f" =
      f at *
  obtain ⟨⟨k, rfl⟩, hd, -, hg, hf, h1, hk⟩ := hcs
  obtain ⟨hF1, hF2⟩ := hF
  obtain ⟨hl, hX⟩ := B.of_deriv ((hasDerivAt_add_mul e f t).const_mul g) (mul_ne_zero hg hf) hF2
  have hL := B.ln_ne _ hl h1
  have hu0 := K.ne_zero _ _ hF1.self_of_nhds
  have hD : ∀ z, z ∈ DG ((k : 𝕜) + 1) := fun z => gc.add_one _ _ (hDG k hk z)
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have hA := (hX (g * (e + -(c * f * d⁻¹)))).1
  have hi : ∀ u : 𝕜, u ≠ 0 → P.powDefined u ((k : 𝕜) + 1) := fun u h => e2 ▸ K.int_defined u _ h
  have hi' : ∀ u : 𝕜, u ≠ 0 → ¬P.pow u ((k : 𝕜) + 1) = 0 := fun u h => by
    rw [e2, K.pow_int]
    exact zpow_ne_zero _ h
  have h2 := K.int_defined (-d) k (neg_ne_zero.2 hd)
  refine ⟨⟨⟨⟨h2, .inl hd, hA⟩, ⟨⟨hi _ hf, hi _ hg⟩, hl, hi _ hL⟩,
    .inl ⟨⟨hi' _ hf, hi' _ hg⟩, hi' _ hL⟩⟩, ⟨hl, .inl hd⟩, .of_forall fun x => hD _⟩, ?_⟩
  have hz : -(f * g * I.ln F * d⁻¹ * (c + d * t)) = f * g * I.ln F * (c + d * t) * (-d)⁻¹ := by
    rw [inv_neg]
    ring
  have hz0 : -(f * g * I.ln F * d⁻¹ * (c + d * t)) ≠ 0 := by simp [hf, hg, hL, hd, hu0]
  have H := (gp.deriv _ _ (hD _) hz0).2.comp t
    (((hasDerivAt_add_mul c d t).const_mul (f * g * I.ln F * d⁻¹)).fun_neg)
  refine (H.const_mul _).congr_deriv ?_
  have hE : I.exp (I.ln F * (g * (e + f * t))) = I.exp (I.ln F * (g * (e + -(c * f * d⁻¹)))) *
      I.exp (- -(f * g * I.ln F * d⁻¹ * (c + d * t))) := by
    rw [← C.exp_add]
    congr 1
    field_simp
    ring
  rw [(hX _).2, (hX _).2, hE, add_neg_cancel_right, e2]
  simp only [K.pow_int]
  rw [hz, mul_zpow (f * g * I.ln F * (c + d * t)), inv_zpow, mul_zpow, mul_zpow, mul_zpow,
    zpow_add_one₀ hf, zpow_add_one₀ hg, zpow_add_one₀ hL]
  have p1 := zpow_ne_zero k (neg_ne_zero.2 hd)
  have p2 := zpow_ne_zero k hf
  have p3 := zpow_ne_zero k hg
  have p4 := zpow_ne_zero k hL
  field_simp

/-- RUBI 2.1 #4 with the added condition, over ℝ. -/
theorem rule5_nondegenerate_v2fractional_real : CRule.HoldsFX rule5_nondegenerate.heads
    rule5_nondegenerate .real :=
  ⟨by simp [Supported, rule5_nondegenerate.heads, rule5.heads, Heads.incompleteGamma],
    fun E hE => rule5_nondegenerate_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (ExpBase.real
        E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule5_nondegenerate.heads, rule5.heads])))
      (S8_6.IncompleteGammaPow.real E) realGammaDomain_of_pos⟩

/-- RUBI 2.1 #4 with the added condition, over ℂ. -/
theorem rule5_nondegenerate_v2fractional_complex : CRule.HoldsFX rule5_nondegenerate.heads
    rule5_nondegenerate .complex :=
  ⟨by simp [Supported, rule5_nondegenerate.heads, rule5.heads, Heads.incompleteGamma],
    fun E hE => rule5_nondegenerate_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E)
        (ExpBase.complex E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule5_nondegenerate.heads,
          rule5.heads])))
      (S8_6.IncompleteGammaPow.complex E) (fun k h => gammaDomain_of_pos k h.2.2)⟩

end

end OSR.Rubi.S2_1
