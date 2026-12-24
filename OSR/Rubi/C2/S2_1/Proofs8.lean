module

public import OSR.Rubi.C2.S2_1.Stated3
public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Rubi.C8.S8_6.Lemmas
public import OSR.Rubi.C8.S8_6.Lemmas2
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IncompleteGammaPowers
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 2.1: `ExpIntegralEi` and the incomplete gamma function off their branch cuts

Each rule is proved once, where `Off` holds for the argument `z` of the special function: over ℂ
`Off z` says that `z` is off the negative real axis, and over ℝ that the result has a value at `z`. -/

namespace OSR.Rubi.S2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Ei : 𝕜 → 𝕜} {DE : Set 𝕜} {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜} {Off : 𝕜 → Prop}

/-- RUBI 2.1 #3 -/
theorem rule4_at (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    (ei : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hOff : ∀ z, Off z → z ∈ DE)
    (env : String → 𝕜) (hcs : ∀ c ∈ rule4.conditions, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule4.body ∧
      ∀ e ∈ rule4.offCutComplex, DefinedF I P (Function.update env "x" v) e ∧
        Off (evalF I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule4.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule4.result)
        (evalF I P (Function.update env "x" t) rule4.body) t := by
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ei.head, ei.dom, K.pow_neg_one,
    -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "g" = g, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨hd, hf, hg, h1⟩ := hcs
  obtain ⟨hl, hX⟩ := B.of_deriv ((hasDerivAt_add_mul e f t).const_mul g) (mul_ne_zero hg hf)
    (hF.mono fun v h => h.1.1)
  have hL := B.ln_ne _ hl h1
  have hu0 : c + d * t ≠ 0 := K.ne_of_closed_neg_one hF.self_of_nhds.1.2
  have hA := (hX (g * (e + -(c * f * d⁻¹)))).1
  refine ⟨hF.mono fun v h => ⟨⟨⟨.inl hd, hA⟩, .inl hd⟩, ⟨hl, .inl hd⟩, hOff _ h.2.2⟩, ?_⟩
  obtain ⟨G', hG, hG'⟩ := ei.deriv _ (hOff _ hF.self_of_nhds.2.2)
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

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.expIntegralEi], fun E hE env hcs t hF =>
    rule4_at (Off := (· ≠ 0)) (PowerCalc.realWith E) (FunCalc.realWith E) (ExpBase.real E)
      (S8_3.expIntegralEiCalc_real (hE.single (by simp [rule4.heads]))) (fun _ h => h) env hcs t (by
        have K := PowerCalc.realWith E
        simp [rule4, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and] at hcs hF ⊢
        obtain ⟨hd, hf, hg, h1⟩ := hcs
        obtain ⟨hl, -⟩ := (ExpBase.real E).of_deriv ((hasDerivAt_add_mul (env "e") (env "f") t).const_mul
          (env "g")) (mul_ne_zero hg hf) (hF.mono fun v h => h.1)
        exact hF.mono fun v h => ⟨h, ⟨hl, .inl hd⟩, by
          simp [hf, hg, hd, K.ne_of_closed_neg_one h.2, (ExpBase.real E).ln_ne _ hl h1]⟩)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.expIntegralEi], fun E hE =>
    ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule4, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and] at hcs hF ⊢
      obtain ⟨hd, hf, hg, h1⟩ := hcs
      obtain ⟨hl, -⟩ := (ExpBase.complex E).of_deriv ((hasDerivAt_add_mul (env "e") (env "f") t).const_mul
        (env "g")) (mul_ne_zero hg hf) (hF.mono fun v h => h.1)
      have hL := (ExpBase.complex E).ln_ne _ hl h1
      exact ⟨⟨hl, .inl hd⟩, ((((Varies.var t).const_mul hd).const_add (env "c")).const_mul
        (mul_ne_zero (mul_ne_zero hf hg) (mul_ne_zero hL (inv_ne_zero hd)))).congr fun v => by ring⟩,
    antiderivHoldsUnderF_cutAway half_complex (rule4_at (PowerCalc.complexWith E) (FunCalc.complexWith E)
      (ExpBase.complex E) (S8_3.expIntegralEiCalc_complex (hE.single (by simp [rule4.heads])))
      (fun _ h => h))⟩⟩

/-- RUBI 2.1 #6 -/
theorem rule7_at (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : S8_6.IncompleteGammaPow I P Γ₂ DG)
    (hOff : ∀ z, Off z → ∀ p, P.powDefined z p ∧ z ∈ DG p)
    (env : String → 𝕜) (hcs : ∀ c ∈ rule7.conditions, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule7.body ∧
      ∀ e ∈ rule7.offCutComplex, DefinedF I P (Function.update env "x" v) e ∧
        Off (evalF I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule7.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule7.result)
        (evalF I P (Function.update env "x" t) rule7.body) t := by
  simp [rule7, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head, gc.dom, I.toInt?_eq,
    K.pow_neg_one, -eventually_and] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "F" = F, env "g" = g, env "e" = e, env "f" =
      f at *
  obtain ⟨⟨hkd, k, hk⟩, hd, hf, hg, h1⟩ := hcs
  rw [hk] at *
  obtain ⟨hl, hX⟩ := B.of_deriv ((hasDerivAt_add_mul e f t).const_mul g) (mul_ne_zero hg hf)
    (hF.mono fun v h => h.1.2)
  have hL := B.ln_ne _ hl h1
  have hA := (hX (g * (e + -(c * f * d⁻¹)))).1
  have hW : -(f * g * I.ln F * d⁻¹) ≠ 0 := by simp [hf, hg, hL, hd]
  have ew : ∀ x, -(f * g * I.ln F * (c + d * x) * d⁻¹) = -(f * g * I.ln F * d⁻¹ * (c + d * x)) :=
    fun x => by ring
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have h5 : P.powDefined (-(f * g * I.ln F * d⁻¹)) (k + 1) := e2 ▸ K.int_defined _ _ hW
  have h3 : ∀ x, P.powDefined (c + d * x) m → P.powDefined (c + d * x) (m + -k) := fun x h => by
    simpa using K.shift_defined _ m (-k) h
  simp only [ew]
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h4 := hOff _ h.2.2
    simp [h3 v h.1.1, h4, h5, hA, hd, hl, hkd, h.1.1, A.ne_zero _ _ h5, A.ne_zero _ _ (h4 _).1]
  have hz := fun p => hOff _ hF.self_of_nhds.2.2 p
  have hu := K.ne_zero _ _ hF.self_of_nhds.1.1
  have H := gammaPow_deriv gp K A (power_up K hF.self_of_nhds.1.1).2
    (((hasDerivAt_add_mul c d t).const_mul (f * g * I.ln F * d⁻¹)).fun_neg) (hz (m + 1)).2
    (hz (m + 1)).1 (by rw [(power_up K hF.self_of_nhds.1.1).1]; ring)
  refine ((H.const_mul (-(P.pow F (g * (e + -(c * f * d⁻¹))) * d⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
    (hF.mono fun x h => ?_)
  · have hE : I.exp (I.ln F * (g * (e + f * t))) = I.exp (I.ln F * (g * (e + -(c * f * d⁻¹)))) *
        I.exp (- -(f * g * I.ln F * d⁻¹ * (c + d * t))) := by
      rw [← C.exp_add]
      congr 1
      field_simp
      ring
    rw [(hX _).2, (hX _).2, hE, (power_up K hF.self_of_nhds.1.1).1]
    field_simp
  · have hx := K.ne_zero _ _ h.1.1
    have h6 : ∀ u, u ≠ 0 → P.pow u (m + 1) = P.pow u (m + -k) * u ^ (k + 1) := fun u hu => by
      rw [← K.pow_add_int _ _ _ hu]
      congr 1
      push_cast
      ring
    have h7 : -(f * g * I.ln F * d⁻¹ * (c + d * x)) = -(f * g * I.ln F * d⁻¹) * (c + d * x) := by ring
    have h8 := A.ne_zero _ _ (hOff _ h.2.2 (m + -k)).1
    dsimp only
    rw [h6 _ hx, h6 _ (h7 ▸ mul_ne_zero hW hx), e2, K.pow_int, h7, mul_zpow]
    rw [h7] at h8
    have h9 := zpow_ne_zero (k + 1) hW
    have h10 := zpow_ne_zero (k + 1) hx
    generalize (-(f * g * I.ln F * d⁻¹)) ^ (k + 1) = a1 at *
    generalize (c + d * x) ^ (k + 1) = a2 at *
    field_simp

theorem rule7_nondegenerate_v2fractional_real : CRule.HoldsFX rule7_nondegenerate.heads
    rule7_nondegenerate .real :=
  ⟨by simp [Supported, rule7_nondegenerate.heads, rule7.heads, Heads.incompleteGamma],
    fun E hE env hcs t hF => rule7_at (Off := (0 < ·)) (PowerCalc.realWith E) (PowerAlg.realWith E)
      (FunCalc.realWith E) (ExpBase.real E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule7_nondegenerate.heads, rule7.heads])))
      (S8_6.IncompleteGammaPow.real E) (fun _ h _ => ⟨.inl h, .inl h⟩) env
      (fun c h => hcs c (by
        simp only [rule7, rule7_nondegenerate, List.mem_cons, List.not_mem_nil] at h ⊢
        tauto)) t (by
        simp [rule7_nondegenerate, rule7, CondF, DefinedF, evalF, (PowerCalc.realWith E).pow_neg_one,
          (Interp.real.withExt E).toInt?_eq, -eventually_and] at hcs hF ⊢
        obtain ⟨hm, hd, hg, hf, h1, -, ⟨hl, -⟩, hn⟩ := hcs
        refine hF.mono fun v h => ⟨h, ⟨hl, .inl hd⟩, ?_⟩
        have h2 : 0 < env "c" + env "d" * v := h.1.resolve_right fun h => h.2.elim hm
        have h3 : env "f" * env "g" * (Interp.real.withExt E).ln (env "F") * (env "d")⁻¹ < 0 := hn
        exact mul_neg_of_neg_of_pos h3 h2)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.incompleteGamma], fun E hE =>
    ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule7, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and] at hcs hF ⊢
      obtain ⟨-, hd, hf, hg, h1⟩ := hcs
      obtain ⟨hl, -⟩ := (ExpBase.complex E).of_deriv ((hasDerivAt_add_mul (env "e") (env "f") t).const_mul
        (env "g")) (mul_ne_zero hg hf) (hF.mono fun v h => h.2)
      have hL := (ExpBase.complex E).ln_ne _ hl h1
      exact ⟨⟨hl, .inl hd⟩, ((((Varies.var t).const_mul hd).const_add (env "c")).const_mul
        (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hf hg) (mul_ne_zero hL (inv_ne_zero hd))))).congr
          fun v => by ring⟩,
    antiderivHoldsUnderF_cutAway half_complex (rule7_at (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (FunCalc.complexWith E) (ExpBase.complex E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule7.heads])))
      (S8_6.IncompleteGammaPow.complex E) (fun _ h _ => ⟨.inl h, .inl h⟩))⟩⟩

end OSR.Rubi.S2_1
