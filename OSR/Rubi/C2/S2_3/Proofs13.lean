module

public import OSR.Rubi.C2.S2_3.Stated3
public import OSR.Rubi.C2.S2_3.Stated5
public import OSR.Rubi.C2.S2_3.Stated7
public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.IncompleteGammaPowers
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Rubi.C8.S8_6.Lemmas

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md)

Exponentials of powers and of quadratics: `ExpIntegralEi`, `Erf`, and the incomplete gamma function.
-/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Ei GE : 𝕜 → 𝕜} {DE : Set 𝕜} {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜}

/-- RUBI 2.3 #10 with the added condition, in any interpretation with these laws. -/
theorem rule11_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I
    P) (Q : RootCalc I) (S : SignCalc I) (hE : IsErf I GE) :
    AntiderivHoldsUnderF I P "x" rule11_nondegenerate.conditions rule11_nondegenerate.body
        rule11_nondegenerate.result := by
  intro env hcs t hF
  simp [rule11_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head,
    hE.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hb', hd, h1, hl', hbL⟩ := hcs
  have hb : b ≠ 0 := neg_ne_zero.1 (Q.ne_of_pos (Q.neg_pos _ hb'))
  obtain ⟨hl, hX⟩ := B.of_deriv_two (q := fun v => a + b * (c + d * v) ^ 2)
    (r := fun v => 2 * b * d * (c + d * v)) (t := t)
    (.of_forall fun v => ((((hasDerivAt_add_mul c d v).fun_pow 2).const_mul b).const_add
        a).congr_deriv
      (by push_cast; ring)) ((hasDerivAt_add_mul c d t).const_mul _) (by simp [hb, hd]) hF
  obtain ⟨hr, hr0⟩ := Q.pos _ (Q.neg_pos _ hbL)
  have hsq := Q.sq _ hr
  have hA := (hX a).1
  have hpi := S.rootPi
  have hpi0 := S.rootPi_ne
  refine ⟨by from_hyps, ?_⟩
  have H := hE.comp ((hasDerivAt_add_mul c d t).mul_const (I.root (-(b * I.ln F)) 2))
  refine ((H.const_mul _).mul_const _).congr_deriv ?_
  have hE' : I.exp (I.ln F * (a + b * (c + d * t) ^ 2)) = I.exp (I.ln F * a) *
      (I.exp (((c + d * t) * I.root (-(b * I.ln F)) 2) ^ 2))⁻¹ := by
    rw [← C.exp_neg, ← C.exp_add]
    congr 1
    linear_combination (c + d * t) ^ 2 * hsq
  rw [(hX _).2, (hX _).2, hE']
  have h2 := C.exp_ne (((c + d * t) * I.root (-(b * I.ln F)) 2) ^ 2)
  generalize I.exp (((c + d * t) * I.root (-(b * I.ln F)) 2) ^ 2) = v at *
  generalize I.root (-(b * I.ln F)) 2 = r at *
  field_simp

/-- RUBI 2.3 #10 with the added condition, over ℝ. -/
theorem rule11_nondegenerate_v2fractional_real : CRule.HoldsFX rule11_nondegenerate.heads
    rule11_nondegenerate .real :=
  ⟨by simp [Supported, rule11_nondegenerate.heads, rule11.heads, Heads.erf],
    fun E hE => rule11_nondegenerate_holdsF (PowerCalc.realWith E) (FunCalc.realWith E)
        (ExpBase.real E) (RootCalc.real E) (SignCalc.real E)
      (IsErf.real (by simp [rule11_nondegenerate.heads, rule11.heads]) hE)⟩

/-- RUBI 2.3 #10 with the added condition, over ℂ. -/
theorem rule11_nondegenerate_v2fractional_complex : CRule.HoldsFX rule11_nondegenerate.heads
    rule11_nondegenerate .complex :=
  ⟨by simp [Supported, rule11_nondegenerate.heads, rule11.heads, Heads.erf],
    fun E hE => rule11_nondegenerate_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E)
        (ExpBase.complex E) (RootCalc.complex E) (SignCalc.complex E)
      (IsErf.complex (by simp [rule11_nondegenerate.heads, rule11.heads]) hE)⟩

/-- RUBI 2.3 #12 with the added condition, in any interpretation with these laws. -/
theorem rule14_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc
    I) (B : ExpBase I P) (T : PosPow I P) (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) (gp :
    S8_6.IncompleteGammaPow I P Γ₂ DG)
    (hDP : ∀ s z, I.lt 0 z → z ∈ DG s) :
    AntiderivHoldsUnderF I P "x" rule14_nondegenerate.conditions rule14_nondegenerate.body
        rule14_nondegenerate.result := by
  intro env hcs t hF
  simp [rule14_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hn : n ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) n := ‹_›
  have hu0 := K.ne_zero _ _ hp.self_of_nhds
  have hp0 := A.ne_zero _ _ hp.self_of_nhds
  have hD1 := K.hasDerivAt_comp' (f := fun v => c + d * v) hp.self_of_nhds (hasDerivAt_add_mul c d
      t)
  obtain ⟨hl, hX⟩ := B.of_deriv ((hD1.const_mul b).const_add a)
    (by simp [hb, hn, hp0, hd, hu0]) ‹∀ᶠ x in 𝓝 t, P.powDefined F (a + b * P.pow (c + d * x) n)›
  have hA := (hX a).1
  have hw : ∀ᶠ x in 𝓝 t, I.lt 0 (-(b * P.pow (c + d * x) n * I.ln F)) := hp.mono fun x h => by
    rw [show -(b * P.pow (c + d * x) n * I.ln F) = -(b * I.ln F) * P.pow (c + d * x) n by ring]
    exact T.mul _ _ (T.neg _ ‹_›) (T.even _ _ ‹_› h)
  have hDw : ∀ s, ∀ᶠ x in 𝓝 t, -(b * P.pow (c + d * x) n * I.ln F) ∈ DG s := fun s =>
    hw.mono fun x h => hDP _ _ h
  have hsw : ∀ s, ∀ᶠ x in 𝓝 t, P.powDefined (-(b * P.pow (c + d * x) n * I.ln F)) s := fun s =>
    hw.mono fun x h => T.any _ _ h
  have hw0 := T.ne _ hw.self_of_nhds
  have hDW := ((hD1.const_mul b).mul_const (I.ln F)).fun_neg
  have hE : I.exp (I.ln F * (a + b * P.pow (c + d * t) n)) = I.exp (I.ln F * a) *
      I.exp (- -(b * P.pow (c + d * t) n * I.ln F)) := by
    rw [← C.exp_add]
    congr 1
    ring
  have hs := hsw n⁻¹
  have hs' : ∀ᶠ x in 𝓝 t, (¬d = 0 ∧ ¬n = 0) ∧ ¬P.pow (-(b * P.pow (c + d * x) n * I.ln F)) n⁻¹ = 0 ∨
      P.powDefined (d * n * P.pow (-(b * P.pow (c + d * x) n * I.ln F)) n⁻¹) (-1) :=
    hs.mono fun x h => .inl ⟨⟨hd, hn⟩, A.ne_zero _ _ h⟩
  have hD := hDw n⁻¹
  refine ⟨by from_hyps, ?_⟩
  have H := gammaPow_deriv gp K A (hasDerivAt_add_mul c d t) hDW hD.self_of_nhds hs.self_of_nhds
    (by field_simp)
  convert H.const_mul (-(P.pow F a * (n⁻¹ * d⁻¹))) using 1
  · funext v
    ring
  · rw [(hX _).2, (hX _).2, hE]
    have hl0 : I.ln F ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.1 hw0)
    field_simp

/-- RUBI 2.3 #12 with the added condition, over ℝ. -/
theorem rule14_nondegenerate_v2fractional_real : CRule.HoldsFX rule14_nondegenerate.heads
    rule14_nondegenerate .real :=
  ⟨by simp [Supported, rule14_nondegenerate.heads, rule14.heads, Heads.incompleteGamma],
    fun E hE => rule14_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
        (FunCalc.realWith E) (ExpBase.real E) (PosPow.real E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule14_nondegenerate.heads,
          rule14.heads])))
      (S8_6.IncompleteGammaPow.real E) (fun _ _ h => .inl h)⟩

/-- RUBI 2.3 #14, in any interpretation with these laws. -/
theorem rule16_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B :
    ExpBase I P) (ei : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hDE : ∀ z, z ≠ 0 → z
    ∈ DE) :
    AntiderivHoldsUnderF I P "x" rule16.conditions rule16.body rule16.result := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ei.head, ei.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" =
      e, env "f" = f at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hn : n ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) n := ‹_›
  have hu0 := K.ne_zero _ _ hp.self_of_nhds
  have hp0 := A.ne_zero _ _ hp.self_of_nhds
  have hD1 := K.hasDerivAt_comp' (f := fun v => c + d * v) hp.self_of_nhds (hasDerivAt_add_mul c d
      t)
  obtain ⟨hl, hX⟩ := B.of_deriv ((hD1.const_mul b).const_add a)
    (by simp [hb, hn, hp0, hd, hu0]) ‹∀ᶠ x in 𝓝 t, P.powDefined F (a + b * P.pow (c + d * x) n)›
  have hA := (hX a).1
  have hL := B.ln_ne _ hl ‹_›
  have hD : ∀ᶠ x in 𝓝 t, b * P.pow (c + d * x) n * I.ln F ∈ DE :=
    hp.mono fun x h => hDE _ (by simp [hb, hL, A.ne_zero _ _ h])
  have hf : f ≠ 0 := ‹_›
  refine ⟨by from_hyps, ?_⟩
  obtain ⟨G', hG, hG'⟩ := ei.deriv _ hD.self_of_nhds
  have H := hG.comp t ((hD1.const_mul b).mul_const (I.ln F))
  refine ((H.const_mul _).mul_const _).congr_deriv ?_
  have hE : I.exp (I.ln F * (a + b * P.pow (c + d * t) n)) = I.exp (I.ln F * a) *
      I.exp (b * P.pow (c + d * t) n * I.ln F) := by
    rw [← C.exp_add]
    congr 1
    ring
  have hc : d * (e + f * t) = f * (c + d * t) := by linear_combination ‹d * e + -(c * f) = 0›
  have hx : e + f * t = f * (c + d * t) * d⁻¹ := by rw [← hc]; field_simp
  rw [(hX _).2, (hX _).2, hE, ← hG', hx]
  field_simp

/-- RUBI 2.3 #14, over ℝ. -/
theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads, Heads.expIntegralEi],
    fun E hE => rule16_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E)
        (ExpBase.real E)
      (S8_3.expIntegralEiCalc_real (hE.single (by simp [rule16.heads])))
      (fun _ h => h)⟩

/-- RUBI 2.3 #93 with the added condition, in any interpretation with these laws. -/
theorem rule24_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc
    I) (B : ExpBase I P) (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : S8_6.IncompleteGammaPow I P
    Γ₂ DG)
    (hDG : ∀ k : ℤ, I.lt 0 (k : 𝕜) → ∀ z, z ∈ DG k) :
    AntiderivHoldsUnderF I P "x" rule24_nondegenerate.conditions rule24_nondegenerate.body
        rule24_nondegenerate.result := by
  intro env hcs t hF
  simp [rule24_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "F" = F, env "a" = a, env "b" = b, env "c" =
      c, env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  obtain ⟨k, hk⟩ := ‹∃ k : ℤ, (m + 1) * n⁻¹ = k›
  have hk0 : I.lt 0 (k : 𝕜) := hk ▸ ‹I.lt 0 ((m + 1) * n⁻¹)›
  have hor : (∃ k : ℤ, m = k) ∨ I.lt 0 (f * d⁻¹) :=
    ‹(∃ k : ℤ, m = k) ∨ (¬d = 0 ∨ P.powDefined d (-1)) ∧ _›.imp_right And.right
  rw [hk]
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hn : n ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) n := ‹_›
  have hu0 := K.ne_zero _ _ hp.self_of_nhds
  have hp0 := A.ne_zero _ _ hp.self_of_nhds
  have hD1 := K.hasDerivAt_comp' (f := fun v => c + d * v) hp.self_of_nhds (hasDerivAt_add_mul c d
      t)
  obtain ⟨hl, hX⟩ := B.of_deriv ((hD1.const_mul b).const_add a)
    (by simp [hb, hn, hp0, hd, hu0]) ‹∀ᶠ x in 𝓝 t, P.powDefined F (a + b * P.pow (c + d * x) n)›
  have hA := (hX a).1
  have hL := B.ln_ne _ hl ‹_›
  have hf : f ≠ 0 := ‹_›
  have he : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) m := ‹_›
  have hD : ∀ z, z ∈ DG (k : 𝕜) := hDG k hk0
  have hm : m = n * k + ((-1 : ℤ) : 𝕜) := by
    have hk' : m + 1 = n * k := by rw [← hk]; field_simp
    push_cast
    linear_combination hk'
  have hc : d * (e + f * t) = f * (c + d * t) := by linear_combination ‹d * e + -(c * f) = 0›
  have hx : e + f * t = f * d⁻¹ * (c + d * t) := by field_simp; linear_combination hc
  obtain ⟨hk1, hk2⟩ := A.mul_int _ _ k hp.self_of_nhds
  have hu : P.powDefined (c + d * t) m := hm ▸ K.shift_defined _ _ (-1) hk1
  have hum : P.pow (c + d * t) m = P.pow (c + d * t) n ^ k * (c + d * t)⁻¹ := by
    rw [hm, K.pow_add_int _ _ _ hu0, hk2, zpow_neg_one]
  obtain ⟨hfd, hfm⟩ := A.mul_base _ _ _ hor (hx ▸ he.self_of_nhds) hu
  have hW : -(b * I.ln F) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hb hL)
  have h5 := K.int_defined _ k hW
  have h6 : ¬P.pow (-(b * I.ln F)) (k : 𝕜) = 0 := A.ne_zero _ _ h5
  have h7 : ∀ᶠ x in 𝓝 t, -(b * P.pow (c + d * x) n * I.ln F) ∈ DG (k : 𝕜) := .of_forall fun x => hD
      _
  refine ⟨by from_hyps, ?_⟩
  have ew : -(b * P.pow (c + d * t) n * I.ln F) = -(b * I.ln F) * P.pow (c + d * t) n := by ring
  have H := (gp.deriv _ _ (hD (-(b * P.pow (c + d * t) n * I.ln F)))
    (ew ▸ mul_ne_zero hW hp0)).2.comp t ((hD1.const_mul b).mul_const (I.ln F)).fun_neg
  refine ((H.const_mul _).fun_neg).congr_deriv ?_
  have hE : I.exp (I.ln F * (a + b * P.pow (c + d * t) n)) = I.exp (I.ln F * a) *
      I.exp (- -(b * P.pow (c + d * t) n * I.ln F)) := by
    rw [← C.exp_add]
    congr 1
    ring
  have e1 : (k : 𝕜) + -1 = ((k - 1 : ℤ) : 𝕜) := by push_cast; ring
  rw [(hX _).2, (hX _).2, hE, hx, hfm, hum, e1, K.pow_int, K.pow_int, ew, mul_zpow,
    zpow_sub_one₀ hW, zpow_sub_one₀ hp0]
  have p1 := zpow_ne_zero k hW
  generalize hw : -(b * I.ln F) = w at *
  field_simp
  linear_combination I.exp (I.ln F * a) * P.pow (f / d) m * I.exp (-(w * P.pow (c + d * t) n)) * hw

/-- RUBI 2.3 #93 with the added condition, over ℝ. -/
theorem rule24_nondegenerate_v2fractional_real : CRule.HoldsFX rule24_nondegenerate.heads
    rule24_nondegenerate .real :=
  ⟨by simp [Supported, rule24_nondegenerate.heads, rule24.heads, Heads.incompleteGamma],
    fun E hE => rule24_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
        (FunCalc.realWith E) (ExpBase.real E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule24_nondegenerate.heads,
          rule24.heads])))
      (S8_6.IncompleteGammaPow.real E) realGammaDomain_of_pos⟩

/-- RUBI 2.3 #93 with the added condition, over ℂ. -/
theorem rule24_nondegenerate_v2fractional_complex : CRule.HoldsFX rule24_nondegenerate.heads
    rule24_nondegenerate .complex :=
  ⟨by simp [Supported, rule24_nondegenerate.heads, rule24.heads, Heads.incompleteGamma],
    fun E hE => rule24_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
        (FunCalc.complexWith E) (ExpBase.complex E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule24_nondegenerate.heads,
          rule24.heads])))
      (S8_6.IncompleteGammaPow.complex E) (fun k h => gammaDomain_of_pos k h.2.2)⟩

/-- RUBI 2.3 #21 with the added condition, in any interpretation with these laws. -/
theorem rule25_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc
    I) (B : ExpBase I P) (T : PosPow I P) (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) (gp :
    S8_6.IncompleteGammaPow I P Γ₂ DG)
    (hDP : ∀ s z, I.lt 0 z → z ∈ DG s) :
    AntiderivHoldsUnderF I P "x" rule25_nondegenerate.conditions rule25_nondegenerate.body
        rule25_nondegenerate.result := by
  intro env hcs t hF
  simp [rule25_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "F" = F, env "a" = a, env "b" = b, env "c" =
      c, env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hn : n ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) n := ‹_›
  have hu0 := K.ne_zero _ _ hp.self_of_nhds
  have hp0 := A.ne_zero _ _ hp.self_of_nhds
  have hD1 := K.hasDerivAt_comp' (f := fun v => c + d * v) hp.self_of_nhds (hasDerivAt_add_mul c d
      t)
  obtain ⟨hl, hX⟩ := B.of_deriv ((hD1.const_mul b).const_add a)
    (by simp [hb, hn, hp0, hd, hu0]) ‹∀ᶠ x in 𝓝 t, P.powDefined F (a + b * P.pow (c + d * x) n)›
  have hA := (hX a).1
  have hw : ∀ᶠ x in 𝓝 t, I.lt 0 (-(b * P.pow (c + d * x) n * I.ln F)) := hp.mono fun x h => by
    rw [show -(b * P.pow (c + d * x) n * I.ln F) = -(b * I.ln F) * P.pow (c + d * x) n by ring]
    exact T.mul _ _ (T.neg _ ‹_›) (T.even _ _ ‹_› h)
  have hDw : ∀ s, ∀ᶠ x in 𝓝 t, -(b * P.pow (c + d * x) n * I.ln F) ∈ DG s := fun s =>
    hw.mono fun x h => hDP _ _ h
  have hsw : ∀ s, ∀ᶠ x in 𝓝 t, P.powDefined (-(b * P.pow (c + d * x) n * I.ln F)) s := fun s =>
    hw.mono fun x h => T.any _ _ h
  have hw0 := T.ne _ hw.self_of_nhds
  have hDW := ((hD1.const_mul b).mul_const (I.ln F)).fun_neg
  have hE : I.exp (I.ln F * (a + b * P.pow (c + d * t) n)) = I.exp (I.ln F * a) *
      I.exp (- -(b * P.pow (c + d * t) n * I.ln F)) := by
    rw [← C.exp_add]
    congr 1
    ring
  have hf : f ≠ 0 := ‹_›
  have he : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) m := ‹_›
  have hs := hsw ((m + 1) * n⁻¹)
  have hs' : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬n = 0) ∧
      ¬P.pow (-(b * P.pow (c + d * x) n * I.ln F)) ((m + 1) * n⁻¹) = 0 ∨
      P.powDefined (f * n * P.pow (-(b * P.pow (c + d * x) n * I.ln F)) ((m + 1) * n⁻¹)) (-1) :=
    hs.mono fun x h => .inl ⟨⟨hf, hn⟩, A.ne_zero _ _ h⟩
  have hD := hDw ((m + 1) * n⁻¹)
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + 1) :=
    defined_near K 1 he (by push_cast; rfl)
  obtain ⟨hq, H2⟩ := power_up K he.self_of_nhds
  have hc : d * (e + f * t) = f * (c + d * t) := by linear_combination ‹d * e + -(c * f) = 0›
  have hx : e + f * t = f * (c + d * t) * d⁻¹ := by rw [← hc]; field_simp
  refine ⟨by from_hyps, ?_⟩
  have H := gammaPow_deriv gp K A H2 hDW hD.self_of_nhds hs.self_of_nhds (by
    rw [hq, hx]
    field_simp)
  convert H.const_mul (-(P.pow F a * (n⁻¹ * f⁻¹))) using 1
  · funext v
    ring
  · rw [(hX _).2, (hX _).2, hE, hq, hx]
    have hl0 : I.ln F ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.1 hw0)
    field_simp

/-- RUBI 2.3 #21 with the added condition, over ℝ. -/
theorem rule25_nondegenerate_v2fractional_real : CRule.HoldsFX rule25_nondegenerate.heads
    rule25_nondegenerate .real :=
  ⟨by simp [Supported, rule25_nondegenerate.heads, rule25.heads, Heads.incompleteGamma],
    fun E hE => rule25_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
        (FunCalc.realWith E) (ExpBase.real E) (PosPow.real E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule25_nondegenerate.heads,
          rule25.heads])))
      (S8_6.IncompleteGammaPow.real E) (fun _ _ h => .inl h)⟩

/-- RUBI 2.3 #41, in any interpretation with these laws. -/
theorem rule45_holdsF [CharZero 𝕜] (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P) (ei :
    IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hDE : ∀ z, z ≠ 0 → z ∈ DE) :
    AntiderivHoldsUnderF I P "x" rule45.conditions rule45.body rule45.result := by
  intro env hcs t hF
  simp [rule45, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ei.head, ei.dom,
    I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hbc, hb, hc, he, h1⟩ := hcs
  obtain ⟨hF1, hF2⟩ := hF
  have hu : ∀ᶠ x in 𝓝 t, d + e * x ≠ 0 := hF2.mono fun x h => K.ne_of_closed_neg_one h
  have hx : ∀ x, b + 2 * c * x = 2 * c * (d + e * x) * e⁻¹ := fun x => by
    field_simp
    linear_combination hbc
  have hu0 := hu.self_of_nhds
  have hq : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    refine ((hasDerivAt_add_mul a b t).fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  obtain ⟨hl, hX⟩ := B.of_deriv hq (by simp [hx, hc, hu0, he]) hF1
  have hL := B.ln_ne _ hl h1
  have hD : ∀ᶠ x in 𝓝 t, (b + 2 * c * x) ^ 2 * I.ln F * (c⁻¹ * 4⁻¹) ∈ DE :=
    hu.mono fun x h => hDE _ (by simp [hx, hc, h, he, hL])
  have hA := (hX (a + -(b ^ 2 * (c⁻¹ * 4⁻¹)))).1
  refine ⟨by from_hyps, ?_⟩
  obtain ⟨G', hG, hG'⟩ := ei.deriv _ hD.self_of_nhds
  have H := hG.comp t ((((hasDerivAt_add_mul b (2 * c) t).fun_pow 2).mul_const (I.ln F)).mul_const
    (c⁻¹ * 4⁻¹))
  refine (H.const_mul _).congr_deriv ?_
  have hE : I.exp (I.ln F * (a + b * t + c * t ^ 2)) =
      I.exp (I.ln F * (a + -(b ^ 2 * (c⁻¹ * 4⁻¹)))) *
        I.exp ((b + 2 * c * t) ^ 2 * I.ln F * (c⁻¹ * 4⁻¹)) := by
    rw [← C.exp_add]
    congr 1
    field_simp
    ring
  rw [(hX _).2, (hX _).2, hE, ← hG']
  simp only [hx]
  push_cast
  field_simp

/-- RUBI 2.3 #41, over ℝ. -/
theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads, Heads.expIntegralEi],
    fun E hE => rule45_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (ExpBase.real E)
      (S8_3.expIntegralEiCalc_real (hE.single (by simp [rule45.heads])))
      (fun _ h => h)⟩

/-- RUBI 2.3 #66 with the added condition, in any interpretation with these laws. -/
theorem rule81_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I
    P) (Q : RootCalc I) (S : SignCalc I) (hE : IsErf I GE) :
    AntiderivHoldsUnderF I P "x" rule81_nondegenerate.conditions rule81_nondegenerate.body
        rule81_nondegenerate.result := by
  intro env hcs t hF
  simp [rule81_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head,
    hE.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b at *
  obtain ⟨hb, h1, ⟨hl', haL⟩, -, hbL⟩ := hcs
  have h2' : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain ⟨hF1, hF2⟩ := hF
  have ht : ∀ᶠ x in 𝓝 t, x ≠ 0 := hF1.mono fun x h => h.elim id fun h h0 =>
    K.ne_zero _ _ h (by simp [h0])
  have ht0 := ht.self_of_nhds
  have ht' : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := ht.mono fun _ => .inl
  simp only [K.pow_ofNat] at hF2 ⊢
  have hq : ∀ v ≠ 0, HasDerivAt (fun v => (a + b * v ^ 4) * (v ^ 2)⁻¹)
      (2 * b * v - 2 * a * (v ^ 3)⁻¹) v := fun v hv => by
    refine ((((hasDerivAt_pow 4 v).const_mul b).const_add a).fun_mul
      ((hasDerivAt_pow 2 v).fun_inv (pow_ne_zero 2 hv))).congr_deriv ?_
    push_cast
    field_simp
    ring
  obtain ⟨hl, hX⟩ := (B.rigid F _ t (hq t ht0).continuousAt hF2).resolve_left fun hc => hb (by
    have e1 : ∀ᶠ v in 𝓝 t, b * v ^ 4 = a := by
      filter_upwards [hc.eventually_nhds, ht] with v h h0
      have := (hq v h0).unique ((hasDerivAt_const v _).congr_of_eventuallyEq h)
      field_simp at this
      linear_combination (1 / 2 : 𝕜) * this
    have e2 := (((hasDerivAt_pow 4 t).const_mul b).congr_of_eventuallyEq
      (e1.mono fun v h => h.symm)).unique (hasDerivAt_const t a)
    simpa [ht0] using e2)
  obtain ⟨hr, hr0⟩ := Q.pos _ (Q.neg_pos _ hbL)
  obtain ⟨hs, hs0⟩ := Q.pos _ (Q.neg_pos _ haL)
  have hr2 := Q.sq _ hr
  have hs2 := Q.sq _ hs
  have hpi := S.rootPi
  have hpi0 := S.rootPi_ne
  generalize I.root (-(a * I.ln F)) 2 = p at *
  generalize I.root (-(b * I.ln F)) 2 = q at *
  refine ⟨by from_hyps, ?_⟩
  have H1 := hE.comp (((square_deriv' (a := p) (b := q) (t := t))).fun_mul (hasDerivAt_inv ht0))
  have H2 := hE.comp ((((hasDerivAt_pow 2 t).const_mul q).fun_neg.const_add p).fun_mul
    (hasDerivAt_inv ht0))
  refine (((H1.const_mul _).mul_const _).fun_add ((H2.const_mul _).mul_const _).fun_neg).congr_deriv
      ?_
  have hE1 : I.exp (I.ln F * ((a + b * t ^ 4) * (t ^ 2)⁻¹)) = I.exp (2 * p * q) *
      (I.exp (((p + q * t ^ 2) * t⁻¹) ^ 2))⁻¹ := by
    rw [← C.exp_neg, ← C.exp_add]
    congr 1
    field_simp
    linear_combination hs2 + t ^ 4 * hr2
  have hE2 : I.exp (I.ln F * ((a + b * t ^ 4) * (t ^ 2)⁻¹)) = I.exp (-(2 * p * q)) *
      (I.exp (((p + -(q * t ^ 2)) * t⁻¹) ^ 2))⁻¹ := by
    rw [← C.exp_neg, ← C.exp_add]
    congr 1
    field_simp
    linear_combination hs2 + t ^ 4 * hr2
  rw [(hX _).2]
  have p1 := C.exp_ne (((p + q * t ^ 2) * t⁻¹) ^ 2)
  have p2 := C.exp_ne (((p + -(q * t ^ 2)) * t⁻¹) ^ 2)
  generalize I.exp (((p + q * t ^ 2) * t⁻¹) ^ 2) = v1 at *
  generalize I.exp (((p + -(q * t ^ 2)) * t⁻¹) ^ 2) = v2 at *
  generalize I.exp (I.ln F * ((a + b * t ^ 4) * (t ^ 2)⁻¹)) = v3 at *
  have hE1' : I.exp (2 * p * q) = v3 * v1 := by rw [hE1]; field_simp
  have hE2' : I.exp (-(2 * p * q)) = v3 * v2 := by rw [hE2]; field_simp
  rw [hE1', hE2']
  push_cast
  field_simp
  ring

/-- RUBI 2.3 #66 with the added condition, over ℝ. -/
theorem rule81_nondegenerate_v2fractional_real : CRule.HoldsFX rule81_nondegenerate.heads
    rule81_nondegenerate .real :=
  ⟨by simp [Supported, rule81_nondegenerate.heads, rule81.heads, Heads.erf],
    fun E hE => rule81_nondegenerate_holdsF (PowerCalc.realWith E) (FunCalc.realWith E)
        (ExpBase.real E) (RootCalc.real E) (SignCalc.real E)
      (IsErf.real (by simp [rule81_nondegenerate.heads, rule81.heads]) hE)⟩

/-- RUBI 2.3 #66 with the added condition, over ℂ. -/
theorem rule81_nondegenerate_v2fractional_complex : CRule.HoldsFX rule81_nondegenerate.heads
    rule81_nondegenerate .complex :=
  ⟨by simp [Supported, rule81_nondegenerate.heads, rule81.heads, Heads.erf],
    fun E hE => rule81_nondegenerate_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E)
        (ExpBase.complex E) (RootCalc.complex E) (SignCalc.complex E)
      (IsErf.complex (by simp [rule81_nondegenerate.heads, rule81.heads]) hE)⟩

/-- Rubi 4.17.3.0 2.3 #99 with the added condition, in any interpretation with these laws. -/
theorem rule99_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (B : ExpBase
    I P) (T : PosPow I P) (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : S8_6.IncompleteGammaPow I P
    Γ₂ DG)
    (hDP : ∀ s z, I.lt 0 z → z ∈ DG s) :
    AntiderivHoldsUnderF I P "x" rule99_nondegenerate.conditions rule99_nondegenerate.body
        rule99_nondegenerate.result := by
  intro env hcs t hF
  simp [rule99_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "F" = F, env "d" = d, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" =
      m at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hn : n ≠ 0 := ‹_›
  have hm : m ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) n := ‹_›
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (c * P.pow (a + b * x) n) m := ‹_›
  have hu0 := K.ne_zero _ _ hp.self_of_nhds
  have hp0 := A.ne_zero _ _ hp.self_of_nhds
  have hq0 := A.ne_zero _ _ hq.self_of_nhds
  have hD1 := K.hasDerivAt_comp' (f := fun v => c * P.pow (a + b * v) n) hq.self_of_nhds
    ((K.hasDerivAt_comp' (f := fun v => a + b * v) hp.self_of_nhds
      (hasDerivAt_add_mul a b t)).const_mul c)
  obtain ⟨hl, hX⟩ := B.of_deriv (hD1.const_mul d) (by simp [hd, hc, hb, hn, hm, hp0, hq0, hu0]) ‹_›
  have hw : ∀ᶠ x in 𝓝 t, I.lt 0 (-(d * P.pow (c * P.pow (a + b * x) n) m * I.ln F)) :=
    hq.mono fun x h => by
      rw [show -(d * P.pow (c * P.pow (a + b * x) n) m * I.ln F) =
        -(d * I.ln F) * P.pow (c * P.pow (a + b * x) n) m by ring]
      exact T.mul _ _ (T.neg _ ‹_›) (T.even _ _ ‹_› h)
  have hD : ∀ᶠ x in 𝓝 t, -(d * P.pow (c * P.pow (a + b * x) n) m * I.ln F) ∈ DG (n⁻¹ * m⁻¹) :=
    hw.mono fun x h => hDP _ _ h
  have hs : ∀ᶠ x in 𝓝 t,
      P.powDefined (-(d * P.pow (c * P.pow (a + b * x) n) m * I.ln F)) (n⁻¹ * m⁻¹) :=
    hw.mono fun x h => T.any _ _ h
  have hs' : ∀ᶠ x in 𝓝 t, ((¬b = 0 ∧ ¬m = 0) ∧ ¬n = 0) ∧
      ¬P.pow (-(d * P.pow (c * P.pow (a + b * x) n) m * I.ln F)) (n⁻¹ * m⁻¹) = 0 ∨
      P.powDefined (b * m * n *
        P.pow (-(d * P.pow (c * P.pow (a + b * x) n) m * I.ln F)) (n⁻¹ * m⁻¹)) (-1) :=
    hs.mono fun x h => .inl ⟨⟨⟨hb, hm⟩, hn⟩, A.ne_zero _ _ h⟩
  have hw0 := T.ne _ hw.self_of_nhds
  refine ⟨by from_hyps, ?_⟩
  have H := gammaPow_deriv gp K A (hasDerivAt_add_mul a b t)
    ((hD1.const_mul d).mul_const (I.ln F)).fun_neg hD.self_of_nhds hs.self_of_nhds (by field_simp)
  convert H.const_mul (-(n⁻¹ * (m⁻¹ * b⁻¹))) using 1
  · funext v
    ring
  · rw [(hX _).2, neg_neg, mul_comm (I.ln F)]
    have hl0 : I.ln F ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.1 hw0)
    field_simp

/-- Rubi 4.17.3.0 2.3 #99 with the added condition, over ℝ. -/
theorem rule99_nondegenerate_v2fractional_real : CRule.HoldsFX rule99_nondegenerate.heads
    rule99_nondegenerate .real :=
  ⟨by simp [Supported, rule99_nondegenerate.heads, rule99.heads, Heads.incompleteGamma],
    fun E hE => rule99_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
        (ExpBase.real E) (PosPow.real E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule99_nondegenerate.heads,
          rule99.heads])))
      (S8_6.IncompleteGammaPow.real E) (fun _ _ h => .inl h)⟩

end

end OSR.Rubi.S2_3
