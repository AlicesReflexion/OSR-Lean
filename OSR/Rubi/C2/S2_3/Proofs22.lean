module

public import OSR.Rubi.C2.S2_3.Stated5
public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Rubi.C8.S8_6.Lemmas
public import OSR.Rubi.C8.S8_6.Lemmas2
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.IncompleteGammaPowers
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: `ExpIntegralEi` and the incomplete gamma function off their branch cuts

Each rule is proved once, where `Off` holds for the argument `z` of the special function: over ℂ
`Off z` says that `z` is off the negative real axis, and over ℝ that the result has a value at `z`. -/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Ei : 𝕜 → 𝕜} {DE : Set 𝕜} {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜} {Off : 𝕜 → Prop}

omit [CharZero 𝕜] in
/-- The derivative of `N w^(-s) Γ(s, w)` for `w = -b V ln(F)`, where `N' / N = s V' / V`. -/
theorem gamma_exp (K : PowerCalc I P) (A : PowerAlg I P) (gp : S8_6.IncompleteGammaPow I P Γ₂ DG)
    {N V : 𝕜 → 𝕜} {N' V' b l s t : 𝕜} (hN : HasDerivAt N N' t) (hV : HasDerivAt V V' t)
    (h : N' * V t = s * V' * N t)
    (hw : P.powDefined (-(b * V t * l)) s ∧ -(b * V t * l) ∈ DG s) :
    HasDerivAt (fun v => N v * (P.pow (-(b * V v * l)) s)⁻¹ * Γ₂ s (-(b * V v * l)))
      (-(N t * I.exp (b * V t * l) * V' * (V t)⁻¹)) t := by
  have h0 := K.ne_zero _ _ hw.1
  have h1 : b ≠ 0 := fun h => h0 (by simp [h])
  have h2 : l ≠ 0 := fun h => h0 (by simp [h])
  have h3 : V t ≠ 0 := fun h => h0 (by simp [h])
  refine (gammaPow_deriv gp K A hN ((hV.const_mul b).mul_const l).fun_neg hw.2 hw.1
    (by linear_combination -b * l * h)).congr_deriv ?_
  rw [neg_neg]
  field_simp

theorem neg_of_lt {E : Ext ℝ} {u v : ℝ} (h : (Interp.real.withExt E).lt 0 u) (e : v = -u) : v < 0 :=
  have h : (0 : ℝ) < u := h
  e ▸ neg_neg_of_pos h

/-- `u ^ n` is not constant. -/
theorem varies_pow (E : Ext ℂ) {c d n t : ℂ} (hd : d ≠ 0) (hn : n ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (c + d * v) n) :
    Varies t fun v => (PowerExt.complexWith E).pow (c + d * v) n :=
  (((Varies.var t).const_mul hd).const_add c).pow hn h

/-- RUBI 2.3 #12 -/
theorem rule14_at (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : S8_6.IncompleteGammaPow I P Γ₂ DG)
    (hOff : ∀ z, Off z → ∀ p, P.powDefined z p ∧ z ∈ DG p)
    (env : String → 𝕜) (hcs : ∀ c ∈ rule14.conditions, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule14.body ∧
      ∀ e ∈ rule14.offCutComplex, DefinedF I P (Function.update env "x" v) e ∧
        Off (evalF I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule14.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule14.result)
        (evalF I P (Function.update env "x" t) rule14.body) t := by
  simp [rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head, gc.dom, K.pow_neg_one,
    K.pow_two, -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hb, hd, hn, h1⟩ := hcs
  have hX := B.monomial K A hb hd hn hF.self_of_nhds.1.1 (hF.mono fun v h => h.1.2)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h2 := hOff _ h.2.2 n⁻¹
    simp [h2, (hX.2 a).1, h.1.1, h.2.1, hd, hn, A.ne_zero _ _ h2.1]
  have h2 := hF.self_of_nhds.1.1
  have hu := K.ne_zero _ _ h2
  have hV := A.ne_zero _ _ h2
  have H := gamma_exp K A gp (hasDerivAt_add_mul c d t) (deriv_monomial K h2) (by field_simp)
    (hOff _ hF.self_of_nhds.2.2 n⁻¹)
  refine ((H.const_mul (-(P.pow F a * (d * n)⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [hX.add C, (hX.2 (b * _)).2, show I.ln F * (b * P.pow (c + d * t) n) =
      b * P.pow (c + d * t) n * I.ln F by ring]
    field_simp
  · simp only [mul_inv]
    ring

theorem rule14_nondegenerate_v2fractional_real : CRule.HoldsFX rule14_nondegenerate.heads
    rule14_nondegenerate .real :=
  ⟨by simp [Supported, rule14_nondegenerate.heads, rule14.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rule14_at (Off := (0 < ·)) (PowerCalc.realWith E) (PowerAlg.realWith E)
      (FunCalc.realWith E) (ExpBase.real E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule14_nondegenerate.heads, rule14.heads])))
      (S8_6.IncompleteGammaPow.real E) (fun _ h _ => ⟨.inl h, .inl h⟩) env
      (fun c h => hcs c (by
        simp only [rule14, rule14_nondegenerate, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        have T := PosPow.real E
        simp [rule14_nondegenerate, rule14, CondF, DefinedF, evalF, (PowerCalc.realWith E).pow_neg_one,
          (Interp.real.withExt E).toInt?_eq, -eventually_and] at hcs hF ⊢
        casesm* _ ∧ _
        have L : (Interp.real.withExt E).lnDefined (env "F") := ‹_›
        refine hF.mono fun v h => ⟨h, ⟨h.1, L⟩, ?_⟩
        exact neg_of_lt (T.mul _ _ (T.neg _ ‹_›) (T.even _ _ ‹_› h.1)) (by ring))⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads, Heads.incompleteGamma], fun E hE =>
    ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule14, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨hb, hd, hn, h1⟩ := hcs
      have hX := (ExpBase.complex E).monomial K (PowerAlg.complexWith E) hb hd hn hF.self_of_nhds.1
        (hF.mono fun v h => h.2)
      have hL := (ExpBase.complex E).ln_ne _ hX.1 h1
      exact ⟨hF.mono fun v h => ⟨h.1, hX.1⟩, ((varies_pow E hd hn (hF.mono fun v h => h.1)).const_mul
        (neg_ne_zero.2 (mul_ne_zero hb hL))).congr fun v => by ring⟩,
    antiderivHoldsUnderF_cutAway half_complex (rule14_at (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (FunCalc.complexWith E) (ExpBase.complex E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule14.heads])))
      (S8_6.IncompleteGammaPow.complex E) (fun _ h _ => ⟨.inl h, .inl h⟩))⟩⟩

omit [CharZero 𝕜] in
/-- RUBI 2.3 #14 -/
theorem rule16_at (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    (ei : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hOff : ∀ z, Off z → z ∈ DE)
    (env : String → 𝕜) (hcs : ∀ c ∈ rule16.conditions, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule16.body ∧
      ∀ e ∈ rule16.offCutComplex, DefinedF I P (Function.update env "x" v) e ∧
        Off (evalF I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule16.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule16.result)
        (evalF I P (Function.update env "x" t) rule16.body) t := by
  simp [rule16, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ei.head, ei.dom, K.pow_neg_one,
    K.pow_two, -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f at *
  obtain ⟨he, hb, hd, hf, hn, h1⟩ := hcs
  have hX := B.monomial K A hb hd hn hF.self_of_nhds.1.1.1 (hF.mono fun v h => h.1.1.2)
  have hL := B.ln_ne _ hX.1 h1
  refine ⟨hF.mono fun v h => ⟨⟨(hX.2 a).1, ⟨h.2.1, hOff _ h.2.2⟩⟩, .inl ⟨hf, hn⟩⟩, ?_⟩
  have h2 := hF.self_of_nhds.1.1.1
  have hu := K.ne_zero _ _ h2
  have hV := A.ne_zero _ _ h2
  obtain ⟨G', hG, hG'⟩ := ei.deriv _ (hOff _ hF.self_of_nhds.2.2)
  have H := hG.comp t (((deriv_monomial K h2).const_mul b).mul_const (I.ln F))
  refine ((H.const_mul _).mul_const _).congr_deriv ?_
  have hx : e + f * t = f * (c + d * t) * d⁻¹ := by
    field_simp
    linear_combination he
  rw [hX.add C, (hX.2 (b * _)).2, show I.ln F * (b * P.pow (c + d * t) n) =
    b * P.pow (c + d * t) n * I.ln F by ring, ← hG', hx]
  field_simp

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads, Heads.expIntegralEi], fun E hE env hcs t hF =>
    rule16_at (Off := (· ≠ 0)) (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E)
      (ExpBase.real E) (S8_3.expIntegralEiCalc_real (hE.single (by simp [rule16.heads]))) (fun _ h => h) env hcs t (by
        have K := PowerCalc.realWith E
        have A := PowerAlg.realWith E
        simp [rule16, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and] at hcs hF ⊢
        obtain ⟨-, hb, hd, -, hn, h1⟩ := hcs
        have hX := (ExpBase.real E).monomial K A hb hd hn hF.self_of_nhds.1.1 (hF.mono fun v h => h.1.2)
        exact hF.mono fun v h => ⟨h, ⟨h.1.1, hX.1⟩, by
          simp [hb, A.ne_zero _ _ h.1.1, (ExpBase.real E).ln_ne _ hX.1 h1]⟩)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads, Heads.expIntegralEi], fun E hE =>
    ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule16, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨-, hb, hd, -, hn, h1⟩ := hcs
      have hX := (ExpBase.complex E).monomial K (PowerAlg.complexWith E) hb hd hn hF.self_of_nhds.1.1
        (hF.mono fun v h => h.1.2)
      have hL := (ExpBase.complex E).ln_ne _ hX.1 h1
      exact ⟨hF.mono fun v h => ⟨h.1.1, hX.1⟩, ((varies_pow E hd hn (hF.mono fun v h => h.1.1)).const_mul
        (mul_ne_zero hb hL)).congr fun v => by ring⟩,
    antiderivHoldsUnderF_cutAway half_complex (rule16_at (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (FunCalc.complexWith E) (ExpBase.complex E)
      (S8_3.expIntegralEiCalc_complex (hE.single (by simp [rule16.heads]))) (fun _ h => h))⟩⟩

/-- RUBI 2.3 #21 -/
theorem rule25_at (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : S8_6.IncompleteGammaPow I P Γ₂ DG)
    (hOff : ∀ z, Off z → ∀ p, P.powDefined z p ∧ z ∈ DG p)
    (env : String → 𝕜) (hcs : ∀ c ∈ rule25.conditions, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule25.body ∧
      ∀ e ∈ rule25.offCutComplex, DefinedF I P (Function.update env "x" v) e ∧
        Off (evalF I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule25.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule25.result)
        (evalF I P (Function.update env "x" t) rule25.body) t := by
  simp [rule25, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head, gc.dom, K.pow_neg_one,
    K.pow_two, -eventually_and] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨he, hb, hd, hf, hn, h1⟩ := hcs
  have hX := B.monomial K A hb hd hn hF.self_of_nhds.1.2.1 (hF.mono fun v h => h.1.2.2)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h2 := hOff _ h.2.2 ((m + 1) * n⁻¹)
    have h3 : P.powDefined (e + f * v) (m + 1) := by simpa using K.shift_defined _ m 1 h.1.1
    simp [h2, h3, (hX.2 a).1, h.2.1, hf, hn, A.ne_zero _ _ h2.1]
  have h2 := hF.self_of_nhds.1.2.1
  have hu := K.ne_zero _ _ h2
  have hV := A.ne_zero _ _ h2
  obtain ⟨hq, H2⟩ := power_up K hF.self_of_nhds.1.1
  have hx : e + f * t = f * (c + d * t) * d⁻¹ := by
    field_simp
    linear_combination he
  have H := gamma_exp K A gp H2 (deriv_monomial K h2) (by rw [hq, hx]; field_simp)
    (hOff _ hF.self_of_nhds.2.2 ((m + 1) * n⁻¹))
  refine ((H.const_mul (-(P.pow F a * (f * n)⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [hX.add C, (hX.2 (b * _)).2, show I.ln F * (b * P.pow (c + d * t) n) =
      b * P.pow (c + d * t) n * I.ln F by ring, hq, hx]
    field_simp
  · simp only [mul_inv]
    ring

theorem rule25_nondegenerate_v2fractional_real : CRule.HoldsFX rule25_nondegenerate.heads
    rule25_nondegenerate .real :=
  ⟨by simp [Supported, rule25_nondegenerate.heads, rule25.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rule25_at (Off := (0 < ·)) (PowerCalc.realWith E) (PowerAlg.realWith E)
      (FunCalc.realWith E) (ExpBase.real E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule25_nondegenerate.heads, rule25.heads])))
      (S8_6.IncompleteGammaPow.real E) (fun _ h _ => ⟨.inl h, .inl h⟩) env
      (fun c h => hcs c (by
        simp only [rule25, rule25_nondegenerate, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        have T := PosPow.real E
        simp [rule25_nondegenerate, rule25, CondF, DefinedF, evalF, (PowerCalc.realWith E).pow_neg_one,
          (Interp.real.withExt E).toInt?_eq, -eventually_and] at hcs hF ⊢
        casesm* _ ∧ _
        have L : (Interp.real.withExt E).lnDefined (env "F") := ‹_›
        refine hF.mono fun v h => ⟨h, ⟨h.2.1, L⟩, ?_⟩
        exact neg_of_lt (T.mul _ _ (T.neg _ ‹_›) (T.even _ _ ‹_› h.2.1)) (by ring))⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads, Heads.incompleteGamma], fun E hE =>
    ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule25, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨-, hb, hd, -, hn, h1⟩ := hcs
      have hX := (ExpBase.complex E).monomial K (PowerAlg.complexWith E) hb hd hn hF.self_of_nhds.2.1
        (hF.mono fun v h => h.2.2)
      have hL := (ExpBase.complex E).ln_ne _ hX.1 h1
      exact ⟨hF.mono fun v h => ⟨h.2.1, hX.1⟩, ((varies_pow E hd hn (hF.mono fun v h => h.2.1)).const_mul
        (neg_ne_zero.2 (mul_ne_zero hb hL))).congr fun v => by ring⟩,
    antiderivHoldsUnderF_cutAway half_complex (rule25_at (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (FunCalc.complexWith E) (ExpBase.complex E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule25.heads])))
      (S8_6.IncompleteGammaPow.complex E) (fun _ h _ => ⟨.inl h, .inl h⟩))⟩⟩

/-- `b + 2 c x` is not 0 where `1/(d + e x)` is defined. -/
theorem square_ne (K : PowerCalc I P) {b c d e v : 𝕜} (hbc : b * e + -(2 * c * d) = 0) (hc : c ≠ 0)
    (he : e ≠ 0) (h : ¬d + e * v = 0 ∨ P.powDefined (d + e * v) (-1)) : b + 2 * c * v ≠ 0 := by
  have hu := K.ne_of_closed_neg_one h
  rw [show b + 2 * c * v = 2 * c * (d + e * v) * e⁻¹ by field_simp; linear_combination hbc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hu) (inv_ne_zero he)

theorem hasExp_square (B : ExpBase I P) (K : PowerCalc I P) {F a b c d e t : 𝕜}
    (hbc : b * e + -(2 * c * d) = 0) (hc : c ≠ 0) (he : e ≠ 0)
    (hF : ∀ᶠ v in 𝓝 t, P.powDefined F (a + b * v + c * v ^ 2) ∧
      (¬d + e * v = 0 ∨ P.powDefined (d + e * v) (-1))) : HasExp I P F := by
  have hq : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    refine ((hasDerivAt_add_mul a b t).fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  exact B.of_deriv hq (square_ne K hbc hc he hF.self_of_nhds.2) (hF.mono fun v h => h.1)

/-- RUBI 2.3 #41 -/
theorem rule45_at (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    (ei : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hOff : ∀ z, Off z → z ∈ DE)
    (env : String → 𝕜) (hcs : ∀ c ∈ rule45.conditions, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule45.body ∧
      ∀ e ∈ rule45.offCutComplex, DefinedF I P (Function.update env "x" v) e ∧
        Off (evalF I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule45.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule45.result)
        (evalF I P (Function.update env "x" t) rule45.body) t := by
  simp [rule45, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ei.head, ei.dom, K.pow_neg_one,
    K.pow_two, -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hbc, hc, he, h1⟩ := hcs
  have hx : ∀ x, b + 2 * c * x = 2 * c * (d + e * x) * e⁻¹ := fun x => by
    field_simp
    linear_combination hbc
  have hu0 : d + e * t ≠ 0 := K.ne_of_closed_neg_one hF.self_of_nhds.1.2
  have hX := hasExp_square B K hbc hc he (hF.mono fun v h => h.1)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · simp [he, hc, (hX.2 _).1, h.2.1, hOff _ h.2.2]
  obtain ⟨G', hG, hG'⟩ := ei.deriv _ (hOff _ hF.self_of_nhds.2.2)
  have H := hG.comp t ((((hasDerivAt_add_mul b (2 * c) t).fun_pow 2).mul_const (I.ln F)).mul_const
    (c⁻¹ * 4⁻¹))
  refine (H.const_mul _).congr_deriv ?_
  rw [show a + b * t + c * t ^ 2 = a + -(b ^ 2 * (c⁻¹ * 4⁻¹)) + (b + 2 * c * t) ^ 2 * (c⁻¹ * 4⁻¹) by
    field_simp; ring, hX.add C (a + _) ((b + 2 * c * t) ^ 2 * _), (hX.2 ((b + 2 * c * t) ^ 2 * _)).2,
    show I.ln F * ((b + 2 * c * t) ^ 2 * (c⁻¹ * 4⁻¹)) = (b + 2 * c * t) ^ 2 * I.ln F * (c⁻¹ * 4⁻¹) by ring,
    ← hG']
  simp only [hx]
  push_cast
  field_simp

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads, Heads.expIntegralEi], fun E hE env hcs t hF =>
    rule45_at (Off := (· ≠ 0)) (PowerCalc.realWith E) (FunCalc.realWith E)
      (ExpBase.real E) (S8_3.expIntegralEiCalc_real (hE.single (by simp [rule45.heads]))) (fun _ h => h) env hcs t (by
        have K := PowerCalc.realWith E
        simp [rule45, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
        generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
        obtain ⟨hbc, hc, he, h1⟩ := hcs
        have hX := hasExp_square (ExpBase.real E) K hbc hc he hF
        exact hF.mono fun v h => ⟨h, ⟨hX.1, .inl hc⟩, by
          simp [square_ne K hbc hc he h.2, hc, (ExpBase.real E).ln_ne _ hX.1 h1]⟩)⟩

theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨by simp [Supported, rule45.heads, Heads.expIntegralEi], fun E hE =>
    ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule45, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
      generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
      obtain ⟨hbc, hc, he, h1⟩ := hcs
      have hX := hasExp_square (ExpBase.complex E) K hbc hc he hF
      have hL := (ExpBase.complex E).ln_ne _ hX.1 h1
      have h2 : Varies t fun v => (b + 2 * c * v) ^ 2 :=
        ((((Varies.var t).const_mul (mul_ne_zero two_ne_zero hc)).const_add b).comp (g := (· ^ 2))
          (g' := fun u => 2 * u) (hF.mono fun v h => ⟨by simpa using hasDerivAt_pow 2 (b + 2 * c * v),
            mul_ne_zero two_ne_zero (square_ne K hbc hc he h.2)⟩))
      exact ⟨⟨hX.1, .inl hc⟩, (h2.const_mul (c := _ * (c⁻¹ * 4⁻¹))
        (mul_ne_zero hL (mul_ne_zero (inv_ne_zero hc) (by norm_num)))).congr
          fun v => by ring⟩,
    antiderivHoldsUnderF_cutAway half_complex (rule45_at (PowerCalc.complexWith E)
      (FunCalc.complexWith E) (ExpBase.complex E)
      (S8_3.expIntegralEiCalc_complex (hE.single (by simp [rule45.heads]))) (fun _ h => h))⟩⟩

omit [CharZero 𝕜] in
/-- The derivative of `(c (a + b x) ^ n) ^ m`. -/
theorem deriv_nested_monomial (K : PowerCalc I P) {a b c n m t : 𝕜} (h1 : P.powDefined (a + b * t) n)
    (h2 : P.powDefined (c * P.pow (a + b * t) n) m) :
    HasDerivAt (fun v => P.pow (c * P.pow (a + b * v) n) m)
      (m * n * b * P.pow (c * P.pow (a + b * t) n) m / (a + b * t)) t := by
  have h3 := K.ne_zero _ _ h2
  have h4 := K.ne_zero _ _ h1
  have h5 := left_ne_zero_of_mul h3
  have h6 := right_ne_zero_of_mul h3
  refine (deriv_pow_comp K ((deriv_monomial K h1).const_mul c) h2).congr_deriv ?_
  field_simp

omit [CharZero 𝕜] in
theorem hasExp_nested_monomial (B : ExpBase I P) (K : PowerCalc I P) (A : PowerAlg I P)
    {F a b c d n m t : 𝕜} (hb : b ≠ 0) (hd : d ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (h1 : P.powDefined (a + b * t) n) (h2 : P.powDefined (c * P.pow (a + b * t) n) m)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined F (d * P.pow (c * P.pow (a + b * v) n) m)) : HasExp I P F :=
  B.of_deriv ((deriv_nested_monomial K h1 h2).const_mul d) (mul_ne_zero hd (div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hm hn) hb) (A.ne_zero _ _ h2)) (K.ne_zero _ _ h1))) h

/-- Rubi 4.17.3.0 2.3 #99 -/
theorem rule99_at (K : PowerCalc I P) (A : PowerAlg I P) (B : ExpBase I P)
    (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : S8_6.IncompleteGammaPow I P Γ₂ DG)
    (hOff : ∀ z, Off z → ∀ p, P.powDefined z p ∧ z ∈ DG p)
    (env : String → 𝕜) (hcs : ∀ c ∈ rule99.conditions, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule99.body ∧
      ∀ e ∈ rule99.offCutComplex, DefinedF I P (Function.update env "x" v) e ∧
        Off (evalF I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule99.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule99.result)
        (evalF I P (Function.update env "x" t) rule99.body) t := by
  simp [rule99, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head, gc.dom, K.pow_neg_one,
    K.pow_two, -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "d" = d, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨hb, hd, hm, hn, h1⟩ := hcs
  have h2 := hF.self_of_nhds.1.1
  have hX := hasExp_nested_monomial B K A hb hd hm hn h2.1 h2.2 (hF.mono fun v h => h.1.2)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h3 := hOff _ h.2.2 (n⁻¹ * m⁻¹)
    simp [h3, h.1.1, h.2.1, hb, hm, hn, A.ne_zero _ _ h3.1]
  have hu := K.ne_zero _ _ h2.1
  have hV := A.ne_zero _ _ h2.2
  have H := gamma_exp K A gp (hasDerivAt_add_mul a b t) (deriv_nested_monomial K h2.1 h2.2)
    (by field_simp) (hOff _ hF.self_of_nhds.2.2 (n⁻¹ * m⁻¹))
  refine ((H.const_mul (-(b * m * n)⁻¹)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [(hX.2 _).2, mul_comm (I.ln F)]
    field_simp
  · simp only [mul_inv]
    ring

theorem rule99_nondegenerate_v2fractional_real : CRule.HoldsFX rule99_nondegenerate.heads
    rule99_nondegenerate .real :=
  ⟨by simp [Supported, rule99_nondegenerate.heads, rule99.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rule99_at (Off := (0 < ·)) (PowerCalc.realWith E) (PowerAlg.realWith E)
      (ExpBase.real E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule99_nondegenerate.heads, rule99.heads])))
      (S8_6.IncompleteGammaPow.real E) (fun _ h _ => ⟨.inl h, .inl h⟩) env
      (fun c h => hcs c (by
        simp only [rule99, rule99_nondegenerate, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        have T := PosPow.real E
        simp [rule99_nondegenerate, rule99, CondF, DefinedF, evalF, (PowerCalc.realWith E).pow_neg_one,
          (Interp.real.withExt E).toInt?_eq, -eventually_and] at hcs hF ⊢
        casesm* _ ∧ _
        have L : (Interp.real.withExt E).lnDefined (env "F") := ‹_›
        refine hF.mono fun v h => ⟨h, ⟨h.1, L⟩, ?_⟩
        exact neg_of_lt (T.mul _ _ (T.neg _ ‹_›) (T.even _ _ ‹_› h.1.2)) (by ring))⟩

theorem rule99_v2fractional_complex : CRule.HoldsFX rule99.heads rule99 .complex :=
  ⟨by simp [Supported, rule99.heads, Heads.incompleteGamma], fun E hE =>
    ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule99, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨hb, hd, hm, hn, h1⟩ := hcs
      have h2 := hF.self_of_nhds.1
      have hX := hasExp_nested_monomial (ExpBase.complex E) K (PowerAlg.complexWith E) hb hd hm hn h2.1 h2.2
        (hF.mono fun v h => h.2)
      have hL := (ExpBase.complex E).ln_ne _ hX.1 h1
      have hc : env "c" ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h2.2)
      exact ⟨hF.mono fun v h => ⟨h.1, hX.1⟩, ((((varies_pow E hb hn (hF.mono fun v h => h.1.1)).const_mul
        hc).pow hm (hF.mono fun v h => h.1.2)).const_mul (neg_ne_zero.2 (mul_ne_zero hd hL))).congr
          fun v => by simp only [PowerExt.complexWith, PowerExt.complex]; ring⟩,
    antiderivHoldsUnderF_cutAway half_complex (rule99_at (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (ExpBase.complex E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule99.heads])))
      (S8_6.IncompleteGammaPow.complex E) (fun _ h _ => ⟨.inl h, .inl h⟩))⟩⟩

end OSR.Rubi.S2_3
