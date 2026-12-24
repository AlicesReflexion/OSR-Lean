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

/-- RUBI 2.1 #3, in any interpretation with these laws. -/
theorem rule4_holdsF [CharZero 𝕜] (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P) (ei :
    IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hDE : ∀ z, z ≠ 0 → z ∈ DE) :
    AntiderivHoldsUnderF I P "x" rule4.conditions rule4.body rule4.result := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ei.head, ei.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "F" = F, env "g" = g, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨hg, hf, hd, h1⟩ := hcs
  obtain ⟨hF1, hF2⟩ := hF
  obtain ⟨hl, hX⟩ := B.of_deriv ((hasDerivAt_add_mul e f t).const_mul g) (mul_ne_zero hg hf) hF1
  have hL := B.ln_ne _ hl h1
  have hu : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 := hF2.mono fun x h => K.ne_of_closed_neg_one h
  have hu0 := hu.self_of_nhds
  have hD : ∀ᶠ x in 𝓝 t, f * g * (c + d * x) * I.ln F * d⁻¹ ∈ DE :=
    hu.mono fun x h => hDE _ (by simp [hf, hg, h, hL, hd])
  have hA := (hX (g * (e + -(c * f * d⁻¹)))).1
  refine ⟨by from_hyps, ?_⟩
  obtain ⟨G', hG, hG'⟩ := ei.deriv _ hD.self_of_nhds
  have H := hG.comp t ((((hasDerivAt_add_mul c d t).const_mul (f * g)).mul_const (I.ln F)).mul_const
    d⁻¹)
  refine (H.const_mul _).congr_deriv ?_
  have hE : I.exp (I.ln F * (g * (e + f * t))) = I.exp (I.ln F * (g * (e + -(c * f * d⁻¹)))) *
      I.exp (f * g * (c + d * t) * I.ln F * d⁻¹) := by
    rw [← C.exp_add]
    congr 1
    field_simp
    ring
  rw [(hX _).2, (hX _).2, hE, ← hG']
  field_simp

/-- RUBI 2.1 #3, over ℝ. -/
theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.expIntegralEi],
    fun E hE => rule4_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (ExpBase.real E)
      (S8_3.expIntegralEiCalc_real (hE.single (by simp [rule4.heads])))
      (fun _ h => h)⟩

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

/-- RUBI 2.1 #6 with the added condition, in any interpretation with these laws. -/
theorem rule7_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc
    I) (B : ExpBase I P) (T : PosPow I P) (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) (gp :
    S8_6.IncompleteGammaPow I P Γ₂ DG)
    (hDP : ∀ s z, I.lt 0 z → z ∈ DG s)
    (hp : ∀ u m : 𝕜, (∀ k : ℤ, ¬m = k) → P.powDefined u m → I.lt 0 u) :
    AntiderivHoldsUnderF I P "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
        rule7_nondegenerate.result := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "F" = F, env "g" = g, env "e" = e, env "f" =
      f at *
  obtain ⟨hm, hd, hg, hf, h1, ⟨hkd, k, hk⟩, -, hneg⟩ := hcs
  rw [hk] at *
  obtain ⟨hF1, hF2⟩ := hF
  obtain ⟨hl, hX⟩ := B.of_deriv ((hasDerivAt_add_mul e f t).const_mul g) (mul_ne_zero hg hf) hF2
  have hA := (hX (g * (e + -(c * f * d⁻¹)))).1
  have hW : I.lt 0 (-(f * g * I.ln F * d⁻¹)) := T.neg _ hneg
  have hW0 := T.ne _ hW
  have hu : ∀ᶠ x in 𝓝 t, I.lt 0 (c + d * x) := hF1.mono fun x h => hp _ _ hm h
  have ew : ∀ x, -(f * g * I.ln F * (c + d * x) * d⁻¹) = -(f * g * I.ln F * d⁻¹) * (c + d * x) :=
    fun x => by ring
  have hz : ∀ᶠ x in 𝓝 t, I.lt 0 (-(f * g * I.ln F * d⁻¹) * (c + d * x)) :=
    hu.mono fun x h => T.mul _ _ hW h
  have hD : ∀ᶠ x in 𝓝 t, -(f * g * I.ln F * d⁻¹ * (c + d * x)) ∈ DG (m + 1) :=
    hz.mono fun x h => hDP _ _ (by rwa [neg_mul] at h)
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + -k) := hu.mono fun x h => T.any _ _ h
  have h4 : ∀ᶠ x in 𝓝 t, P.powDefined (-(f * g * I.ln F * (c + d * x) * d⁻¹)) (m + -k) :=
    hz.mono fun x h => ew x ▸ T.any _ _ h
  have h5 := T.any _ ((k : 𝕜) + 1) hW
  have h6 : ∀ᶠ x in 𝓝 t, (¬d = 0 ∧ ¬P.pow (-(f * g * I.ln F * d⁻¹)) (k + 1) = 0) ∧
      ¬P.pow (-(f * g * I.ln F * (c + d * x) * d⁻¹)) (m + -k) = 0 ∨
      P.powDefined (d * P.pow (-(f * g * I.ln F * d⁻¹)) (k + 1) *
        P.pow (-(f * g * I.ln F * (c + d * x) * d⁻¹)) (m + -k)) (-1) :=
    h4.mono fun x h => .inl ⟨⟨hd, A.ne_zero _ _ h5⟩, A.ne_zero _ _ h⟩
  refine ⟨by from_hyps, ?_⟩
  have hu0 := hu.self_of_nhds
  have hz0 := T.ne _ hz.self_of_nhds
  rw [neg_mul] at hz0
  have H := (gp.deriv _ _ hD.self_of_nhds hz0).2.comp t
    (((hasDerivAt_add_mul c d t).const_mul (f * g * I.ln F * d⁻¹)).fun_neg)
  have p1 := A.ne_zero _ _ (T.any _ (m + -k) hW)
  refine ((H.const_mul (-(P.pow F (g * (e + -(c * f * d⁻¹))) *
    ((P.pow (-(f * g * I.ln F * d⁻¹)) (m + -k))⁻¹ *
      ((P.pow (-(f * g * I.ln F * d⁻¹)) (k + 1))⁻¹ * d⁻¹))))).congr_deriv ?_).congr_of_eventuallyEq
    (hu.mono fun x h => ?_)
  · have hE : I.exp (I.ln F * (g * (e + f * t))) = I.exp (I.ln F * (g * (e + -(c * f * d⁻¹)))) *
        I.exp (- -(f * g * I.ln F * d⁻¹ * (c + d * t))) := by
      rw [← C.exp_add]
      congr 1
      field_simp
      ring
    have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
    have h8 : P.pow (-(f * g * I.ln F * d⁻¹ * (c + d * t))) m =
        P.pow (-(f * g * I.ln F * d⁻¹)) m * P.pow (c + d * t) m := by
      rw [← neg_mul]
      exact (A.mul_base _ _ m (.inr hW) (T.any _ _ hz.self_of_nhds) (T.any _ _ hu0)).2
    rw [(hX _).2, (hX _).2, hE, add_neg_cancel_right, h8, ← neg_mul (f * g * I.ln F * d⁻¹) d,
      K.pow_eq (q := m) (p := m + -k) k hW0 (by ring), e2, K.pow_int, zpow_add_one₀ hW0]
    have p2 := zpow_ne_zero k hW0
    generalize -(f * g * I.ln F * d⁻¹) = w at *
    field_simp
  · have h7 := T.any _ (m + -k) (T.mul _ _ hW h)
    have p3 := A.ne_zero _ _ (T.any _ (m + -k) h)
    simp only [Function.comp, ew]
    rw [(A.mul_base _ _ _ (.inr hW) h7 (T.any _ _ h)).2]
    field_simp

/-- RUBI 2.1 #6 with the added condition, over ℝ. -/
theorem rule7_nondegenerate_v2fractional_real : CRule.HoldsFX rule7_nondegenerate.heads
    rule7_nondegenerate .real :=
  ⟨by simp [Supported, rule7_nondegenerate.heads, rule7.heads, Heads.incompleteGamma],
    fun E hE => rule7_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
        (FunCalc.realWith E) (ExpBase.real E) (PosPow.real E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule7_nondegenerate.heads, rule7.heads])))
      (S8_6.IncompleteGammaPow.real E) (fun _ _ h => .inl h) (fun _ _ hm h => h.resolve_right fun h
          => h.2.elim hm)⟩

end

end OSR.Rubi.S2_1
