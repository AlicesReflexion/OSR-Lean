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

end

end OSR.Rubi.S2_3
