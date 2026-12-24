module

public import OSR.Rubi.C8.S8_6.Lemmas
public import OSR.Rubi.C8.S8_6.Lemmas2
public import OSR.Rubi.C8.S8_6.Proofs4
public import OSR.Rubi.C8.S8_6.Stated
public import OSR.Rubi.C8.S8_6.Stated2
public import OSR.Rubi.C8.S8_6.Stated4
public import OSR.Toolkit.BranchCutBody
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExcludedArguments
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.ElementaryDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 8.6: proofs (core v2 layout, docs/core-v2.md)

The rules for `Γ(n, u)`: by parts, by the recurrence in `n`, and by the substitution `u = a + b x`;
and the rules for `PolyGamma[n, a + b x]` and for powers of the gamma function. -/

namespace OSR.Rubi.S8_6

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Γ₂ Ψ : 𝕜 → 𝕜 → 𝕜} {DG DΨ : 𝕜 → Set 𝕜} {Gm : 𝕜 → 𝕜} {DGm : Set 𝕜}

/-- RUBI 8.6 #6 with the added condition, in any interpretation with these laws. -/
theorem rule7_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (gc :
    S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : S8_6.IncompleteGammaPow I P Γ₂ DG) :
    AntiderivHoldsUnderF I P "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
        rule7_nondegenerate.result := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "b" = b at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) m := ‹_›
  have hG : ∀ᶠ x in 𝓝 t, b * x ∈ DG n := ‹_›
  have hA : ∀ᶠ x in 𝓝 t, ∀ p, P.powDefined (b * x) p ∧ b * x ∈ DG p :=
    hG.mono fun x h => gp.pos _ ‹_› _ h
  have h1 : ∀ᶠ x in 𝓝 t, b * x ∈ DG (m + n + 1) := hA.mono fun x h => (h _).2
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x) m := hA.mono fun x h => (h _).1
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    defined_near K 1 hp (by push_cast; rfl)
  have h4 : ∀ᶠ x in 𝓝 t, (¬b = 0 ∧ ¬m + 1 = 0) ∧ ¬P.pow (b * x) m = 0 ∨
      P.powDefined (b * (m + 1) * P.pow (b * x) m) (-1) :=
    h2.mono fun x h => .inl ⟨⟨hb, hm⟩, A.ne_zero _ _ h⟩
  refine ⟨by from_hyps, ?_⟩
  have hl : ∀ c : 𝕜, HasDerivAt (fun v => c * v) c t := fun c => by
    simpa using (hasDerivAt_id' t).const_mul c
  have hz := K.ne_zero _ _ h2.self_of_nhds
  have hx := right_ne_zero_of_mul hz
  have H1 := (gp.deriv _ _ hG.self_of_nhds hz).2.comp t (hl b)
  have H2 := (gp.deriv _ _ h1.self_of_nhds hz).2.comp t (hl b)
  have H3 := K.hasDerivAt_comp (f := fun v => d * v) h3.self_of_nhds (hl d)
  have H4 := K.hasDerivAt_comp' (f := fun v => d * v) hp.self_of_nhds (hl d)
  have H5 := K.hasDerivAt_comp' (f := fun v => b * v) h2.self_of_nhds (hl b)
  have hz0 := A.ne_zero _ _ h2.self_of_nhds
  have hq : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) := by
    simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp.self_of_nhds)
  have hq2 : P.pow (b * t) (m + n) = P.pow (b * t) m * (P.pow (b * t) (n + -1) * (b * t)) := by
    rw [(A.add _ m n (hA.self_of_nhds _).1 (hA.self_of_nhds _).1).2,
      K.pow_eq (p := n + -1) (q := n) 1 hz (by push_cast; ring), zpow_one]
  refine (((H3.fun_mul H1).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add (((H4.fun_mul H2).fun_mul
    ((H5.fun_inv hz0).mul_const ((m + 1)⁻¹ * b⁻¹))).fun_neg)).congr_deriv ?_
  simp only [Function.comp, add_sub_cancel_right, add_neg_cancel_right, hq, hq2]
  generalize P.pow (b * t) m = v1 at *
  generalize P.pow (d * t) m = v2 at *
  field_simp
  ring

/-- RUBI 8.6 #6 with the added condition, over ℝ. -/
theorem rule7_nondegenerate_v2fractional_real : CRule.HoldsFX rule7_nondegenerate.heads
    rule7_nondegenerate .real :=
  ⟨by simp [Supported, rule7_nondegenerate.heads, rule7.heads, Heads.incompleteGamma],
    fun E hE => rule7_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule7_nondegenerate.heads, rule7.heads])))
      (S8_6.IncompleteGammaPow.real E)⟩

/-- RUBI 8.6 #6 with the added condition, over ℂ. -/
theorem rule7_nondegenerate_v2fractional_complex : CRule.HoldsFX rule7_nondegenerate.heads
    rule7_nondegenerate .complex :=
  ⟨by simp [Supported, rule7_nondegenerate.heads, rule7.heads, Heads.incompleteGamma],
    fun E hE => rule7_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule7_nondegenerate.heads,
          rule7.heads])))
      (S8_6.IncompleteGammaPow.complex E)⟩

/-- RUBI 8.6 #7, in any interpretation with these laws. -/
theorem rule8_holdsF [CharZero 𝕜] (K : PowerCalc I P) (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) :
    AntiderivSubstHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals
        rule8.substs := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have e1 : ∀ x, c + d * x = d * (a + b * x) * b⁻¹ := fun x => by
    field_simp
    linear_combination ‹b * c + -(a * d) = 0›
  have h1 := nhds_affine hb (Q := fun u => u ∈ DG n) ‹_›
  have h2 : ∀ᶠ x in 𝓝 (a + b * t), P.powDefined (d * x * b⁻¹) m :=
    nhds_affine hb (Q := fun u => P.powDefined (d * u * b⁻¹) m)
      ((‹∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) m›).mono fun x h => e1 x ▸ h)
  refine ⟨⟨⟨.inl hb, h2⟩, h1⟩, fun Φ H1 => ⟨.inl hb, ?_⟩⟩
  refine ((H1.comp t affine_deriv').const_mul b⁻¹).congr_deriv ?_
  rw [e1]
  field_simp

/-- RUBI 8.6 #7, over ℝ. -/
theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.incompleteGamma],
    fun E hE => rule8_holdsF (PowerCalc.realWith E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule8.heads])))⟩

/-- RUBI 8.6 #7, over ℂ. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.incompleteGamma],
    fun E hE => rule8_holdsF (PowerCalc.complexWith E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule8.heads])))⟩

/-- RUBI 8.6 #8, in any interpretation with these laws. -/
theorem rule9_holdsShapeF [CharZero 𝕜] (K : PowerCalc I P) (C : FunCalc I) (gc :
    S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : S8_6.IncompleteGammaPow I P Γ₂ DG) :
    rule9.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "b") (.int 0)) (by simp [rule9])
    simpa [rule9, DefinedF, evalF] using eventually_ne_zero_linear (env "a") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule9, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  casesm* _ ∧ _
  have hG : ∀ᶠ x in 𝓝 t, a + b * x ∈ DG n := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have hy : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (n + -1) :=
    (hG.and hz).mono fun x h => (gp.deriv _ _ h.1 h.2).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∧ ¬I.exp (a + b * x) = 0 ∨
      P.powDefined ((c + d * x) * I.exp (a + b * x)) (-1) :=
    hy.mono fun x h => .inl ⟨K.ne_of_closed_neg_one h, C.exp_ne _⟩
  have h3 : ∀ x, a + b * x ∈ DG (n + -1) := fun x => gc.sub_one _
    (‹∃ k : ℤ, n = k›.imp fun k h => (I.toInt?_eq _ _).2 h) ‹I.lt 1 n› _
  refine ⟨⟨⟨h1, h2⟩, .of_forall h3, hy⟩, fun Φ H1 H2 => (H1.fun_add (H2.const_mul _)).congr_deriv
      ?_⟩
  have h4 := gp.step _ _ (h3 t) hz.self_of_nhds
  rw [neg_add_cancel_right] at h4
  rw [h4, C.exp_neg]
  have h5 := K.ne_of_closed_neg_one hy.self_of_nhds
  have h6 := C.exp_ne (a + b * t)
  field_simp
  ring

/-- RUBI 8.6 #8, over ℝ. -/
theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.incompleteGamma],
    fun E hE => rule9_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule9.heads])))
      (S8_6.IncompleteGammaPow.real E)⟩

/-- RUBI 8.6 #8, over ℂ. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.incompleteGamma],
    fun E hE => rule9_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule9.heads])))
      (S8_6.IncompleteGammaPow.complex E)⟩

/-- RUBI 8.6 #23, in any interpretation with these laws. -/
theorem rule10_holdsShapeF [CharZero 𝕜] (K : PowerCalc I P) (C : FunCalc I) (gc :
    S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : S8_6.IncompleteGammaPow I P Γ₂ DG) :
    rule10.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "b") (.int 0)) (by simp [rule10])
    simpa [rule10, DefinedF, evalF] using eventually_ne_zero_linear (env "a") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule10, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) m := ‹_›
  have hG : ∀ᶠ x in 𝓝 t, a + b * x ∈ DG n := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (n + -1) :=
    (hG.and hz).mono fun x h => (gp.deriv _ _ h.1 h.2).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬I.exp (a + b * x) = 0 ∨ P.powDefined (I.exp (a + b * x)) (-1) :=
    .of_forall fun x => .inl (C.exp_ne _)
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 1) :=
    defined_near K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (gp.deriv _ _ hG.self_of_nhds hz.self_of_nhds).2.comp t
    (affine_deriv' (a := a) (b := b))
  obtain ⟨hq, H2⟩ := power_up K hp.self_of_nhds
  refine (((H2.fun_mul H).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add
    (H1.const_mul (b * ((m + 1)⁻¹ * d⁻¹)))).congr_deriv ?_
  simp only [Function.comp, C.exp_neg]
  have h6 := C.exp_ne (a + b * t)
  field_simp
  ring

/-- RUBI 8.6 #23, over ℝ. -/
theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads, Heads.incompleteGamma],
    fun E hE => rule10_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule10.heads])))
      (S8_6.IncompleteGammaPow.real E)⟩

/-- RUBI 8.6 #23, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.incompleteGamma],
    fun E hE => rule10_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule10.heads])))
      (S8_6.IncompleteGammaPow.complex E)⟩

/-- RUBI 8.6 #13 with the added condition, in any interpretation with these laws. -/
theorem rule15_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (pg : S8_6.PolyGammaCalc I Ψ
    DΨ) (hs : ∀ n, n ≠ 0 → ∀ z ∈ DΨ n, z ∈ DΨ (n + -1)) :
    AntiderivHoldsUnderF I P "x" rule15_nondegenerate.conditions rule15_nondegenerate.body
        rule15_nondegenerate.result := by
  intro env hcs t hF
  simp [rule15_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pg.head,
    pg.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hb, hn⟩ := hcs
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DΨ (n + -1) := hF.mono fun x h => hs _ hn _ h
  have H := (pg.deriv _ _ h1.self_of_nhds).comp t (affine_deriv' (a := a) (b := b))
  refine ⟨by from_hyps, (H.mul_const b⁻¹).congr_deriv ?_⟩
  rw [neg_add_cancel_right]
  field_simp

/-- RUBI 8.6 #13 with the added condition, over ℝ. -/
theorem rule15_nondegenerate_v2fractional_real : CRule.HoldsFX rule15_nondegenerate.heads
    rule15_nondegenerate .real :=
  ⟨by simp [Supported, rule15_nondegenerate.heads, rule15.heads, Heads.polyGamma],
    fun E hE => rule15_nondegenerate_holdsF (PowerCalc.realWith E)
      (S8_6.PolyGammaCalc.real (by simp [rule15_nondegenerate.heads, rule15.heads]) hE)
      realPolyGammaDomain_sub_one⟩

/-- RUBI 8.6 #13 with the added condition, over ℂ. -/
theorem rule15_nondegenerate_v2fractional_complex : CRule.HoldsFX rule15_nondegenerate.heads
    rule15_nondegenerate .complex :=
  ⟨by simp [Supported, rule15_nondegenerate.heads, rule15.heads, Heads.polyGamma],
    fun E hE => rule15_nondegenerate_holdsF (PowerCalc.complexWith E)
      (S8_6.PolyGammaCalc.complex (by simp [rule15_nondegenerate.heads, rule15.heads]) hE)
      polyGammaDomain_sub_one⟩

/-- RUBI 8.6 #14 with the added condition, in any interpretation with these laws. -/
theorem rule16_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (pg : S8_6.PolyGammaCalc I Ψ
    DΨ) (hs : ∀ n, n ≠ 0 → ∀ z ∈ DΨ n, z ∈ DΨ (n + -1)) :
    AntiderivRecHoldsF I P "x" rule16_nondegenerate.conditions rule16_nondegenerate.body
        rule16_nondegenerate.result rule16_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule16_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv,
    pg.head, pg.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) m := ‹_›
  have hE : ∀ᶠ x in 𝓝 t, a + b * x ∈ DΨ n := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DΨ (n + -1) := hE.mono fun x h => hs _ ‹¬n = 0› _ h
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + -1) :=
    defined_near K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (pg.deriv _ _ h1.self_of_nhds).comp t (affine_deriv' (a := a) (b := b))
  obtain ⟨hq, H2⟩ := power_down K hp.self_of_nhds
  refine (((H2.fun_mul H).mul_const b⁻¹).fun_add
    ((H1.const_mul (d * m * b⁻¹)).fun_neg)).congr_deriv ?_
  simp only [Function.comp, neg_add_cancel_right]
  field_simp
  ring

/-- RUBI 8.6 #14 with the added condition, over ℝ. -/
theorem rule16_nondegenerate_v2fractional_real : CRule.HoldsFX rule16_nondegenerate.heads
    rule16_nondegenerate .real :=
  ⟨by simp [Supported, rule16_nondegenerate.heads, rule16.heads, Heads.polyGamma],
    fun E hE => rule16_nondegenerate_holdsF (PowerCalc.realWith E)
      (S8_6.PolyGammaCalc.real (by simp [rule16_nondegenerate.heads, rule16.heads]) hE)
      realPolyGammaDomain_sub_one⟩

/-- RUBI 8.6 #14 with the added condition, over ℂ. -/
theorem rule16_nondegenerate_v2fractional_complex : CRule.HoldsFX rule16_nondegenerate.heads
    rule16_nondegenerate .complex :=
  ⟨by simp [Supported, rule16_nondegenerate.heads, rule16.heads, Heads.polyGamma],
    fun E hE => rule16_nondegenerate_holdsF (PowerCalc.complexWith E)
      (S8_6.PolyGammaCalc.complex (by simp [rule16_nondegenerate.heads, rule16.heads]) hE)
      polyGammaDomain_sub_one⟩

/-- RUBI 8.6 #17, in any interpretation with these laws. -/
theorem rule19_holdsF [CharZero 𝕜] (K : PowerCalc I P) (gm : S8_6.GammaCalc I Gm DGm Ψ) (pg :
    S8_6.PolyGammaCalc I Ψ DΨ) :
    AntiderivHoldsUnderF I P "x" rule19.conditions rule19.body rule19.result := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gm.head, gm.dom, pg.head,
    pg.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hn : n ≠ 0 := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DGm := ‹_›
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (Gm (a + b * x)) n := ‹_›
  have H := K.hasDerivAt_comp' (f := fun v => Gm (a + b * v)) h2.self_of_nhds
    ((gm.deriv _ h1.self_of_nhds).comp t (affine_deriv' (a := a) (b := b)))
  refine ⟨by from_hyps, (H.mul_const (n⁻¹ * b⁻¹)).congr_deriv ?_⟩
  have h3 := K.ne_zero _ _ h2.self_of_nhds
  field_simp

/-- RUBI 8.6 #17, over ℝ. -/
theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads, Heads.gamma, Heads.polyGamma],
    fun E hE => rule19_holdsF (PowerCalc.realWith E)
      (S8_6.GammaCalc.real (hE.single (by simp [rule19.heads]))) (S8_6.PolyGammaCalc.real (by simp
          [rule19.heads]) hE)⟩

/-- RUBI 8.6 #17, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads, Heads.gamma, Heads.polyGamma],
    fun E hE => rule19_holdsF (PowerCalc.complexWith E)
      (S8_6.GammaCalc.complex (hE.single (by simp [rule19.heads]))) (S8_6.PolyGammaCalc.complex (by
          simp [rule19.heads]) hE)⟩

/-- RUBI 8.6 #24, in any interpretation with these laws. -/
theorem rule20_holdsF [CharZero 𝕜] (K : PowerCalc I P) (gm : S8_6.GammaCalc I Gm DGm Ψ) (pg :
    S8_6.PolyGammaCalc I Ψ DΨ) :
    AntiderivHoldsUnderF I P "x" rule20.conditions rule20.body rule20.result := by
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gm.head, gm.dom, pg.head,
    pg.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c at *
  casesm* _ ∧ _
  subst c
  have hb : b ≠ 0 := ‹_›
  have hn : n ≠ 0 := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x + 1 ∈ DGm := ‹_›
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (Gm (a + b * x + 1)) n := ‹_›
  have H := K.hasDerivAt_comp' (f := fun v => Gm (a + b * v + 1)) h2.self_of_nhds
    ((gm.deriv _ h1.self_of_nhds).comp t ((affine_deriv' (a := a) (b := b)).add_const 1))
  refine ⟨by from_hyps, (H.mul_const (n⁻¹ * b⁻¹)).congr_deriv ?_⟩
  have h3 := K.ne_zero _ _ h2.self_of_nhds
  rw [show a + 1 + b * t = a + b * t + 1 by ring]
  field_simp

/-- RUBI 8.6 #24, over ℝ. -/
theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.gamma, Heads.polyGamma],
    fun E hE => rule20_holdsF (PowerCalc.realWith E)
      (S8_6.GammaCalc.real (hE.single (by simp [rule20.heads]))) (S8_6.PolyGammaCalc.real (by simp
          [rule20.heads]) hE)⟩

/-- RUBI 8.6 #24, over ℂ. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.gamma, Heads.polyGamma],
    fun E hE => rule20_holdsF (PowerCalc.complexWith E)
      (S8_6.GammaCalc.complex (hE.single (by simp [rule20.heads]))) (S8_6.PolyGammaCalc.complex (by
          simp [rule20.heads]) hE)⟩

/-- RUBI 8.6 #20 at a point near which the powers of `e x` in the result have values, in any
interpretation with these laws. -/
theorem rule23_core [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I)
    (L : LogCalc I) (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : S8_6.IncompleteGammaPow I P Γ₂ DG)
    (he : ∀ u w, I.lnDefined u → P.powDefined u w ∧ P.pow u w = I.exp (I.ln u * w))
    {env : String → 𝕜} {t : 𝕜} (hcs : ∀ c ∈ rule23.conditions, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule23.body)
    (hz : ∀ᶠ x in 𝓝 t,
      env "d" * (env "a" + env "b" * I.ln (env "c" * P.pow x (env "n"))) ≠ 0)
    (hq : ∀ᶠ x in 𝓝 t, P.powDefined (env "e" * x) (env "b" * env "d" * env "n") ∧
      P.powDefined (env "e" * x) (-(env "b" * env "d" * env "n")) ∧
      P.powDefined (env "e" * x) (env "m" + -(env "b" * env "d" * env "n"))) :
    (∀ i ∈ rule23.integrals, ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ rule23.integrals,
          HasDerivAt (Φ i.1) (evalF I P (Function.update env "x" t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env (rule23.integrals.map (·.1)) Φ "x" v)
            rule23.result) ∧
            HasDerivAt (fun v => evalF I P (recEnv env (rule23.integrals.map (·.1)) Φ "x" v)
              rule23.result) (evalF I P (Function.update env "x" t) rule23.body) t := by
  simp [rule23, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv,
    gc.head, gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "p" = p, env "d" = d, env "a" = a, env "b" = b, env "c" =
      c, env "n" = n at *
  casesm* _ ∧ _
  have he0 : e ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * P.pow x n) (b * d) := hl.mono fun x h => (he _ _ h).1
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    defined_near K 1 hp (by push_cast; rfl)
  have h4 := hq.mono fun _ h => h.1
  have hneg := hq.mono fun _ h => h.2.1
  have hx := right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hxe : HasDerivAt (fun v => e * v) e t := by simpa using (hasDerivAt_id' t).const_mul e
  have D1 := K.hasDerivAt_comp' (f := fun v => e * v) h3.self_of_nhds hxe
  have D2 := K.hasDerivAt_comp' (f := fun v => e * v) h4.self_of_nhds hxe
  have D3 := K.hasDerivAt_comp' (f := fun v => c * P.pow v n) h2.self_of_nhds
    ((K.hasDerivAt_var hn.self_of_nhds).const_mul c)
  have hT := A.ne_zero _ _ hn.self_of_nhds
  have hq0 : P.pow (e * t) (b * d * n) ≠ 0 := A.ne_zero _ _ h4.self_of_nhds
  have hu := hasDerivAt_log_arg K L (a := a) (b := b) (d := d) hn.self_of_nhds hl.self_of_nhds
  have hP1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) := by
    simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp.self_of_nhds)
  have hQ := A.ne_zero _ _ h2.self_of_nhds
  have hP2 := (A.add _ m (-(b * d * n)) hp.self_of_nhds hneg.self_of_nhds).2
  have hD : ∀ᶠ x in 𝓝 t, d * (a + b * I.ln (c * P.pow x n)) ∈ DG p := ‹_›
  have h5 := hq.mono fun _ h => h.2.2
  have h6 : ∀ᶠ x in 𝓝 t, P.powDefined (d * (a + b * I.ln (c * P.pow x n))) (p + -1) :=
    hD.mp (hz.mono fun x h0 h => (gp.deriv _ _ h h0).1)
  have h7 : ∀ᶠ x in 𝓝 t, ¬m + 1 = 0 ∧ ¬P.pow (c * P.pow x n) (b * d) = 0 ∨
      P.powDefined ((m + 1) * P.pow (c * P.pow x n) (b * d)) (-1) :=
    h2.mono fun x h => .inl ⟨hm, A.ne_zero _ _ h⟩
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have D4 := (gp.deriv _ _ hD.self_of_nhds (K.ne_zero _ _ h6.self_of_nhds)).2.comp t hu
  have hX : I.exp (-(d * (a + b * I.ln (c * P.pow t n)))) =
      I.exp (-(a * d)) * (P.pow (c * P.pow t n) (b * d))⁻¹ := by
    rw [(he _ _ hl.self_of_nhds).2, ← C.exp_neg, ← C.exp_add]
    congr 1
    ring
  have hP3 := (A.add _ (b * d * n) (-(b * d * n)) h4.self_of_nhds hneg.self_of_nhds).2
  rw [add_neg_cancel, show P.pow (e * t) 0 = 1 by simpa using K.pow_int (e * t) 0] at hP3
  have hP4 : P.pow (e * t) (-(b * d * n)) = (P.pow (e * t) (b * d * n))⁻¹ :=
    eq_inv_of_mul_eq_one_right hP3.symm
  refine (((D1.fun_mul D4).mul_const ((m + 1)⁻¹ * e⁻¹)).fun_add
    (((D2.const_mul (b * d * n * I.exp (-(a * d)))).fun_mul ((D3.fun_inv hQ).mul_const
      (m + 1)⁻¹)).fun_mul H1)).congr_deriv ?_
  have hq1 := hq0
  simp only [Function.comp]
  rw [hX, hP1, hP2, hP4]
  generalize P.pow (c * P.pow t n) (b * d) = v1 at *
  generalize P.pow (e * t) (b * d * n) = v2 at *
  generalize P.pow (d * (a + b * I.ln (c * P.pow t n))) (p + -1) = v3
  generalize Γ₂ _ _ = v4
  field_simp
  ring

/-- `d (a + b ln(c x^n))` is defined near `t` where the integrand is, and it is not constant. -/
theorem rule23_isolated [CharZero 𝕜] (K : PowerCalc I P) (L : LogCalc I) {es : List Cond}
    (h0 : ∀ c ∈ [Cond.ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0)],
        c ∈ es) :
    ExcludedIsolatedF I P "x" es rule23.body rule23.excluded := by
  intro env hcs t hF p hp
  obtain rfl := List.mem_singleton.1 hp
  have hd : env "d" ≠ 0 := by simpa [CondF, DefinedF, evalF] using hcs _ (h0 (.ne (.var "d")
      (.int 0)) (by simp))
  have hb : env "b" ≠ 0 := by simpa [CondF, DefinedF, evalF] using hcs _ (h0 (.ne (.var "b")
      (.int 0)) (by simp))
  have hn : env "n" ≠ 0 := by simpa [CondF, DefinedF, evalF] using hcs _ (h0 (.ne (.var "n")
      (.int 0)) (by simp))
  simp [rule23, DefinedF, DefinedArgsF, evalF, evalArgsF, I.toInt?_eq] at hF ⊢
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := hF
  have h3 := eventually_ne_zero_log K L (a := env "a") hb hn h1.self_of_nhds h2.self_of_nhds
  exact ⟨⟨h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds⟩, hd, h3⟩

/-- Away from the excluded points `d (a + b ln(c x^n))` is not 0. -/
theorem rule23_ne {env : String → 𝕜} {t : 𝕜} {F : Expr}
    (hF : NearAway I P env "x" t F rule23.excluded) :
    ∀ᶠ x in 𝓝 t, env "d" * (env "a" + env "b" * I.ln (env "c" * P.pow x (env "n"))) ≠ 0 :=
  hF.mono fun v h => by
    have h := (h.2 _ (List.mem_singleton.2 rfl)).2
    simpa [evalF] using h

/-- `(e x)^m` has a value where the integrand has. -/
theorem rule23_pow {env : String → 𝕜} {t : 𝕜}
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule23.body) :
    ∀ᶠ x in 𝓝 t, P.powDefined (env "e" * x) (env "m") := hF.mono fun x h => by
  simp [rule23, DefinedF, DefinedArgsF, evalF, evalArgsF, I.toInt?_eq] at h
  exact h.1

/-- RUBI 8.6 #20 with the added condition, over ℝ. -/
theorem rule23_nondegenerate_v2fractional_real : CRule.HoldsFX rule23_nondegenerate.heads
    rule23_nondegenerate .real := by
  refine ⟨by simp [Supported, rule23_nondegenerate.heads, rule23.heads, Heads.incompleteGamma],
      fun E hE => ⟨rule23_isolated (PowerCalc.realWith E) (LogCalc.realWith E)
    (by simp [rule23_nondegenerate]), antiderivRecHoldsF_away.2 fun env hcs t hF => ?_⟩⟩
  have hm : ∀ k : ℤ, env "m" ≠ k := by
    simpa [CondF, DefinedF, evalF, Interp.toInt?_eq] using
      hcs (.nint (.var "m")) (by simp [rule23_nondegenerate])
  have hF1 := hF.mono fun _ h => h.1
  exact rule23_core (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E)
    (LogCalc.realWith E)
    (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule23_nondegenerate.heads, rule23.heads])))
    (S8_6.IncompleteGammaPow.real E) (fun u w (h : 0 < u) => ⟨.inl h, Real.rpow_def_of_pos h w⟩)
    (fun c h => hcs c (by simp only [rule23, rule23_nondegenerate,
        List.mem_cons] at h ⊢; tauto)) hF1
    (rule23_ne hF)
    ((rule23_pow hF1).mono fun _ h => have h := fun q => (PowerInv.real E).any _ _ q hm h
      ⟨h _, h _, h _⟩)

/-- `Gamma[a, z]` in `offLog`. -/
theorem IncompleteGammaCalc.offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex
    [Heads.incompleteGamma]) :
    IncompleteGammaCalc (offLog E) complexIncompleteGamma GammaDomain :=
  let L := IncompleteGammaCalc.complex hE
  ⟨L.head, L.dom, L.add_one, L.sub_one, L.step⟩

theorem IncompleteGammaPow.offLog (E : Ext ℂ) :
    IncompleteGammaPow (offLog E) (offLogPower E) complexIncompleteGamma GammaDomain :=
  let L := IncompleteGammaPow.complex E
  ⟨L.deriv, L.pos, L.step⟩

/-- RUBI 8.6 #20 over ℂ, off the branch cuts of `ln(c x^n)` and `(e x)^(b d n)`. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex := by
  refine holdsFX_offCut_body (by decide) (by simp [Supported, rule23.heads, Heads.incompleteGamma])
      (fun _ _ => cutThin_of_moves (by decide))
    fun E hE => ⟨fun env hcs t hF => rule23_isolated (Laws.offLog E).pow (LogCalc.offLog E)
      (by simp [rule23, CRule.offCut]) env hcs t (eventually_cutAway half_offLog hF).1,
      antiderivRecHoldsF_away.2 fun env hcs t hF => ?_⟩
  obtain ⟨hF1, hc⟩ := eventually_cutAway half_offLog (hF.mono fun _ h => h.1)
  rw [CRule.offCut, evalF_cutAway]
  have hsl : ∀ᶠ v in 𝓝 t, env "e" * v ∈ Complex.slitPlane := hc.mono fun v h => by
    have h := h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    simpa [rule23, CRule.offCut, evalF] using h
  exact rule23_core (Laws.offLog E).pow (Laws.offLog E).alg (FunCalc.offLog E)
    (LogCalc.offLog E) (IncompleteGammaCalc.offLog (hE.single (by simp [rule23.heads])))
    (IncompleteGammaPow.offLog E) (ln_mul_offLog E) hcs hF1
    (rule23_ne hF)
    (hsl.mono fun _ h => ⟨.inl h, .inl h, .inl h⟩)

/-- RUBI 8.6 #20 for an integer `b d n`, over ℂ off the branch cut of `ln(c x^n)`. -/
theorem rule23_integer_shift_v2fractional_complex : CRule.HoldsFX rule23_integer_shift.heads
    rule23_integer_shift .complex := by
  refine holdsFX_offCut_away (by decide) (by simp [Supported, rule23_integer_shift.heads,
      rule23.heads, Heads.incompleteGamma])
    (fun _ _ => cutThin_of_moves (by decide)) fun E hE => ⟨rule23_isolated (Laws.offLog E).pow
      (LogCalc.offLog E) (by simp [rule23_integer_shift]),
      antiderivRecHoldsF_away.2 fun env hcs t hF => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, env "b" * env "d" * env "n" = k := by
    simpa [CondF, DefinedF, evalF, Interp.toInt?_eq] using hcs
      (.int (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))) (by simp
          [rule23_integer_shift])
  have hF1 := hF.mono fun _ h => h.1
  exact rule23_core (Laws.offLog E).pow (Laws.offLog E).alg (FunCalc.offLog E)
    (LogCalc.offLog E) (IncompleteGammaCalc.offLog (hE.single (by simp [rule23_integer_shift.heads,
        rule23.heads])))
    (IncompleteGammaPow.offLog E) (ln_mul_offLog E)
    (fun c h => hcs c (by simp only [rule23, rule23_integer_shift,
        List.mem_cons] at h ⊢; tauto)) hF1
    (rule23_ne hF)
    ((rule23_pow hF1).mono fun _ h => by
      have h0 := (Laws.offLog E).pow.ne_zero _ _ h
      rw [hk]
      exact ⟨.inr ⟨h0, k, rfl⟩, .inr ⟨h0, -k, by push_cast; rfl⟩,
        (Laws.offLog E).pow.defined_of_eq (-k) h (by push_cast; rfl)⟩)

/-- RUBI 8.6 #21, in any interpretation with these laws. -/
theorem rule24_holdsF [CharZero 𝕜] (K : PowerCalc I P) (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) :
    AntiderivSubstHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals
        rule24.substs := by
  intro env hcs t hF
  simp [rule24, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    gc.head, gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "p" = p, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  casesm* _ ∧ _
  have hb : e ≠ 0 := ‹_›
  have h1 := nhds_affine hb (Q := fun u => P.powDefined u n) ‹_›
  have h2 := nhds_affine hb (Q := fun u => I.lnDefined (c * P.pow u n)) ‹_›
  have h3 := nhds_affine hb (Q := fun u => f * (a + b * I.ln (c * P.pow u n)) ∈ DG p) ‹_›
  refine ⟨⟨⟨h1, h2⟩, h3⟩, fun Φ H1 => ⟨.inl hb, ?_⟩⟩
  refine ((H1.comp t affine_deriv').const_mul e⁻¹).congr_deriv ?_
  field_simp

/-- RUBI 8.6 #21, over ℝ. -/
theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.incompleteGamma],
    fun E hE => rule24_holdsF (PowerCalc.realWith E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule24.heads])))⟩

/-- RUBI 8.6 #21, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.incompleteGamma],
    fun E hE => rule24_holdsF (PowerCalc.complexWith E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule24.heads])))⟩

/-- RUBI 8.6 #22, in any interpretation with these laws. -/
theorem rule25_holdsF [CharZero 𝕜] (K : PowerCalc I P) (gc : S8_6.IncompleteGammaCalc I Γ₂ DG) :
    AntiderivSubstHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals
        rule25.substs := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    gc.head, gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "g" = g, env "h" = h, env "m" = m, env "p" = p, env "f" = f, env "a" = a, env "b" =
      b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  casesm* _ ∧ _
  have hb : e ≠ 0 := ‹_›
  have h1 := nhds_affine hb (Q := fun u => P.powDefined u n) ‹_›
  have h2 := nhds_affine hb (Q := fun u => I.lnDefined (c * P.pow u n)) ‹_›
  have h3 := nhds_affine hb (Q := fun u => f * (a + b * I.ln (c * P.pow u n)) ∈ DG p) ‹_›
  have hd : d ≠ 0 := ‹_›
  have e1 : ∀ x, g + h * x = g * (d + e * x) * d⁻¹ := fun x => by
    field_simp
    linear_combination -x * ‹e * g + -(d * h) = 0›
  have h4 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (g * x * d⁻¹) m :=
    nhds_affine hb (Q := fun u => P.powDefined (g * u * d⁻¹) m)
      ((‹∀ᶠ x in 𝓝 t, P.powDefined (g + h * x) m›).mono fun x h => e1 x ▸ h)
  refine ⟨⟨⟨.inl hd, h4⟩, ⟨h1, h2⟩, h3⟩, fun Φ H1 => ⟨.inl hb, ?_⟩⟩
  refine ((H1.comp t affine_deriv').const_mul e⁻¹).congr_deriv ?_
  rw [e1]
  field_simp

/-- RUBI 8.6 #22, over ℝ. -/
theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads, Heads.incompleteGamma],
    fun E hE => rule25_holdsF (PowerCalc.realWith E)
      (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule25.heads])))⟩

/-- RUBI 8.6 #22, over ℂ. -/
theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads, Heads.incompleteGamma],
    fun E hE => rule25_holdsF (PowerCalc.complexWith E)
      (S8_6.IncompleteGammaCalc.complex (hE.single (by simp [rule25.heads])))⟩

end

end OSR.Rubi.S8_6
