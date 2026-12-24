module

public import OSR.Rubi.C8.S8_8.Lemmas
public import OSR.Rubi.C8.S8_8.Stated
public import OSR.Toolkit.BranchCutPoints
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.ElementaryDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: proofs (core v2 layout, docs/core-v2.md)

By parts, with `Li₂(z)' = -ln(1 - z)/z`; the rules leave out the point where `a + b x = 0`. -/

namespace OSR.Rubi.S8_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 8.8 #11, in any interpretation with these laws. -/
theorem rule12_holdsShapeF [CharZero 𝕜] (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis) (hone : ∀
    z ∈ DLis, I.lnDefined (1 - z) ∧ HasDerivAt I.ln (1 - z)⁻¹ (1 - z)) :
    rule12.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "b") (.int 0)) (by simp [rule12])
    simpa [rule12, DefinedF, evalF] using eventually_ne_zero_linear (env "a") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule12, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head,
    pl.dom, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) ∈ DLis := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ (hone _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have hz0 := hz.self_of_nhds
  have H := (pl.deriv 2 _ hD.self_of_nhds (mul_ne_zero hc hz0)).comp t
    ((affine_deriv' (a := a) (b := b)).const_mul c)
  rw [show (2 : 𝕜) - 1 = 1 by norm_num, pl.one _ hD.self_of_nhds, ← e1] at H
  have he : e ≠ 0 := ‹_›
  have h4 := K.ne_of_closed_neg_one 
    (‹∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1)›).self_of_nhds
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H2 := (hone _ hD.self_of_nhds).2
  have e2 : e * (1 - c * (a + b * t)) = -(b * c) * (d + e * t) := by
    linear_combination ‹c * (b * d + -(a * e)) + e = 0›
  have h5 : 1 - c * (a + b * t) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at e2
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hb hc)) h4 e2.symm
  have e3 : (d + e * t)⁻¹ = -(b * c) * (e * (1 - c * (a + b * t)))⁻¹ := by
    rw [e2]; field_simp
  rw [← e1] at H2 h5 e3
  have H3 := H2.comp t ((((hasDerivAt_id' t).const_mul (b * c)).fun_neg).const_add (1 + -(a * c)))
  refine (((H3.fun_mul H).mul_const e⁻¹).fun_add (H1.const_mul (b * e⁻¹))).congr_deriv ?_
  simp only [Function.comp]
  rw [e3]
  generalize 1 + -(a * c) + -(b * c * t) = w at *
  generalize Lis 2 _ = v1
  generalize I.ln w = v2
  field_simp
  ring

/-- RUBI 8.8 #11, over ℝ. -/
theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads, Heads.polyLog],
    fun E hE => rule12_holdsShapeF (PowerCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule12.heads])))
      (ln_one_sub_real E)⟩

/-- RUBI 8.8 #11, over ℂ. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads, Heads.polyLog],
    fun E hE => rule12_holdsShapeF (PowerCalc.complexWith E)
      (PolyLogCalc.complex (hE.single (by simp [rule12.heads])))
      (ln_one_sub_complex E)⟩

/-- RUBI 8.8 #13, in any interpretation with these laws. -/
theorem rule14_holdsShapeF [CharZero 𝕜] (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis) (hone : ∀
    z ∈ DLis, I.lnDefined (1 - z) ∧ HasDerivAt I.ln (1 - z)⁻¹ (1 - z)) :
    rule14.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "b") (.int 0)) (by simp [rule14])
    simpa [rule14, DefinedF, evalF] using eventually_ne_zero_linear (env "a") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head,
    pl.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "c" = c, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) ∈ DLis := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ (hone _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have hz0 := hz.self_of_nhds
  have H := (pl.deriv 2 _ hD.self_of_nhds (mul_ne_zero hc hz0)).comp t
    ((affine_deriv' (a := a) (b := b)).const_mul c)
  rw [show (2 : 𝕜) - 1 = 1 by norm_num, pl.one _ hD.self_of_nhds, ← e1] at H
  have he : e ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) m := ‹_›
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    defined_near K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  obtain ⟨hq, H2⟩ := power_up K hp.self_of_nhds
  refine (((H2.fun_mul H).mul_const ((m + 1)⁻¹ * e⁻¹)).fun_add
    (H1.const_mul (b * ((m + 1)⁻¹ * e⁻¹)))).congr_deriv ?_
  simp only [Function.comp]
  field_simp
  ring

/-- RUBI 8.8 #13, over ℝ. -/
theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.polyLog],
    fun E hE => rule14_holdsShapeF (PowerCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule14.heads])))
      (ln_one_sub_real E)⟩

/-- RUBI 8.8 #13, over ℂ. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads, Heads.polyLog],
    fun E hE => rule14_holdsShapeF (PowerCalc.complexWith E)
      (PolyLogCalc.complex (hE.single (by simp [rule14.heads])))
      (ln_one_sub_complex E)⟩

/-- RUBI 8.8 #14 with the added condition, in any interpretation with these laws. -/
theorem rule16_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (pl :
    PolyLogCalc I Lis DLis) :
    AntiderivRecHoldsF I P "x" rule16_nondegenerate.conditions rule16_nondegenerate.body
        rule16_nondegenerate.result rule16_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule16_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv,
    pl.head, pl.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "c" = c, env "a" = a, env "b" = b, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hb : b ≠ 0 := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hm : (k : 𝕜) + 1 ≠ 0 := fun h => ‹¬(k : 𝕜) = -1› (eq_neg_of_add_eq_zero_left h)
  have hx : ∀ᶠ x in 𝓝 t, P.powDefined x (k : 𝕜) := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) p := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * P.pow (a + b * x) p ∈ DLis := ‹_›
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have h1 : ∀ᶠ x in 𝓝 t, P.powDefined x ((k : 𝕜) + 1) :=
    defined_near K (u := fun v => v) 1 hx (by push_cast; rfl)
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) :=
    hp.mono fun x h => .inl (K.ne_zero _ _ h)
  have h3 : ∀ u : 𝕜, u ≠ 0 → P.powDefined u ((k : 𝕜) + 1) := fun u h => e2 ▸ K.int_defined _ _ h
  have h4 := h3 a ha
  have h5 := h3 b hb
  have h6 := K.int_defined b k hb
  have h7 : ¬P.pow b ((k : 𝕜) + 1) = 0 := A.ne_zero _ _ h5
  have h8 : ¬P.pow b (k : 𝕜) = 0 := A.ne_zero _ _ h6
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hx0 := K.ne_zero _ _ hx.self_of_nhds
  have hu0 := K.ne_zero _ _ hp.self_of_nhds
  have H := pl.hasDerivAt_affine_pow K (s := n + -1) hp.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hp.self_of_nhds)
  rw [neg_add_cancel_right] at H
  have H2 := K.hasDerivAt_var h1.self_of_nhds
  refine (((((H2.const_mul (P.pow b ((k : 𝕜) + 1))).add_const (-P.pow a ((k : 𝕜) + 1))).fun_mul
    H).mul_const ((P.pow b ((k : 𝕜) + 1))⁻¹ * ((k : 𝕜) + 1)⁻¹)).fun_add
      (H1.const_mul (p * ((P.pow b (k : 𝕜))⁻¹ * ((k : 𝕜) + 1)⁻¹)))).congr_deriv ?_
  have hq1 : P.pow t ((k : 𝕜) + 1) = P.pow t (k : 𝕜) * t := by
    simpa using K.pow_add_int t (k : 𝕜) 1 hx0
  have hq2 : P.pow b ((k : 𝕜) + 1) = P.pow b (k : 𝕜) * b := by
    simpa using K.pow_add_int b (k : 𝕜) 1 hb
  rw [hq1, hq2]
  field_simp
  ring

/-- RUBI 8.8 #14 with the added condition, over ℝ. -/
theorem rule16_nondegenerate_v2fractional_real : CRule.HoldsFX rule16_nondegenerate.heads
    rule16_nondegenerate .real :=
  ⟨by simp [Supported, rule16_nondegenerate.heads, rule16.heads, Heads.polyLog],
    fun E hE => rule16_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule16_nondegenerate.heads, rule16.heads])))⟩

/-- RUBI 8.8 #14 with the added condition, over ℂ. -/
theorem rule16_nondegenerate_v2fractional_complex : CRule.HoldsFX rule16_nondegenerate.heads
    rule16_nondegenerate .complex :=
  ⟨by simp [Supported, rule16_nondegenerate.heads, rule16.heads, Heads.polyLog],
    fun E hE => rule16_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (PolyLogCalc.complex (hE.single (by simp [rule16_nondegenerate.heads, rule16.heads])))⟩

/-- RUBI 8.8 #15, in any interpretation with these laws. -/
theorem rule17_holdsShapeF [CharZero 𝕜] (K : PowerCalc I P) (L : LogCalc I) (pl : PolyLogCalc I Lis
    DLis) (hone : ∀ z ∈ DLis, I.lnDefined (1 - z) ∧ HasDerivAt I.ln (1 - z)⁻¹ (1 - z)) :
    rule17.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "b") (.int 0)) (by simp [rule17])
    simpa [rule17, DefinedF, evalF] using eventually_ne_zero_linear (env "a") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule17, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head,
    pl.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "g" = g, env "h" = h, env "f" = f, env "d" = d, env "e" = e, env "n" = n, env "c" =
      c, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) ∈ DLis := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ (hone _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have hz0 := hz.self_of_nhds
  have H := (pl.deriv 2 _ hD.self_of_nhds (mul_ne_zero hc hz0)).comp t
    ((affine_deriv' (a := a) (b := b)).const_mul c)
  rw [show (2 : 𝕜) - 1 = 1 by norm_num, pl.one _ hD.self_of_nhds, ← e1] at H
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (f * P.pow (d + e * x) n) := ‹_›
  have h3 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) :=
    hn.mono fun x h => .inl (K.ne_zero _ _ h)
  have hu0 := K.ne_zero _ _ hn.self_of_nhds
  have hln0 := L.ln_ne _ hl.self_of_nhds
  have hf0 := left_ne_zero_of_mul hln0
  have hT0 := right_ne_zero_of_mul hln0
  have H2 : HasDerivAt (fun v => g + h * I.ln (f * P.pow (d + e * v) n))
      (h * (n * e * (d + e * t)⁻¹)) t := by
    refine ((((L.ln _ hl.self_of_nhds).comp t ((K.hasDerivAt_affine hn.self_of_nhds).const_mul
      f)).const_mul h).const_add g).congr_deriv ?_
    field_simp
  refine ⟨by from_hyps, fun Φ H3 H4 => ⟨by from_hyps, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul H2).fun_mul H).fun_add (H3.const_mul b))).fun_add
    ((H4.const_mul (e * h * n)).fun_neg)).congr_deriv ?_
  simp only [Function.comp]
  generalize I.ln (f * _) = v1
  generalize I.ln (1 + _ + _) = v2
  generalize Lis 2 _ = v3
  field_simp
  ring

/-- RUBI 8.8 #15, over ℝ. -/
theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads, Heads.polyLog],
    fun E hE => rule17_holdsShapeF (PowerCalc.realWith E) (LogCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule17.heads])))
      (ln_one_sub_real E)⟩

/-- RUBI 8.8 #15, over ℂ off the branch cut of `ln(f (d + e x)^n)`. -/
theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  holdsFX_offCut_away (by decide) (by simp [Supported, rule17.heads, Heads.polyLog])
    (fun E _ => cutThin_mul_linear_pow (by decide) (by decide) (by decide) (by decide)
      (by simp [rule17]) (by simp [rule17]) (by simp [rule17]) (by decide) (by decide))
    fun E hE => rule17_holdsShapeF (Laws.offLog E).pow (LogCalc.offLog E)
      (PolyLogCalc.offLog (hE.single (by simp [rule17.heads]))) fun z hz =>
        ⟨one_sub_mem_slitPlane hz, (LogCalc.offLog E).ln _ (one_sub_mem_slitPlane hz)⟩

/-- RUBI 8.8 #18, in any interpretation with these laws. -/
theorem rule20_holdsShapeF [CharZero 𝕜] (K : PowerCalc I P) (L : LogCalc I) (pl : PolyLogCalc I Lis
    DLis) (hone : ∀ z ∈ DLis, I.lnDefined (1 - z) ∧ HasDerivAt I.ln (1 - z)⁻¹ (1 - z)) :
    rule20.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "b") (.int 0)) (by simp [rule20])
    simpa [rule20, DefinedF, evalF] using eventually_ne_zero_linear (env "a") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule20, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head,
    pl.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "g" = g, env "h" = h, env "f" = f, env "d" = d, env "e" = e, env "n" =
      n, env "c" = c, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) ∈ DLis := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ (hone _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have hz0 := hz.self_of_nhds
  have H := (pl.deriv 2 _ hD.self_of_nhds (mul_ne_zero hc hz0)).comp t
    ((affine_deriv' (a := a) (b := b)).const_mul c)
  rw [show (2 : 𝕜) - 1 = 1 by norm_num, pl.one _ hD.self_of_nhds, ← e1] at H
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (f * P.pow (d + e * x) n) := ‹_›
  have h3 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) :=
    hn.mono fun x h => .inl (K.ne_zero _ _ h)
  have hu0 := K.ne_zero _ _ hn.self_of_nhds
  have hln0 := L.ln_ne _ hl.self_of_nhds
  have hf0 := left_ne_zero_of_mul hln0
  have hT0 := right_ne_zero_of_mul hln0
  have H2 : HasDerivAt (fun v => g + h * I.ln (f * P.pow (d + e * v) n))
      (h * (n * e * (d + e * t)⁻¹)) t := by
    refine ((((L.ln _ hl.self_of_nhds).comp t ((K.hasDerivAt_affine hn.self_of_nhds).const_mul
      f)).const_mul h).const_add g).congr_deriv ?_
    field_simp
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hm : (k : 𝕜) + 1 ≠ 0 := fun h => ‹¬(k : 𝕜) = -1› (eq_neg_of_add_eq_zero_left h)
  have hx : ∀ᶠ x in 𝓝 t, P.powDefined x (k : 𝕜) := ‹_›
  have h4 : ∀ᶠ x in 𝓝 t, P.powDefined x ((k : 𝕜) + 1) :=
    defined_near K (u := fun v => v) 1 hx (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H3 H4 => ⟨by from_hyps, ?_⟩⟩
  have hx0 := K.ne_zero _ _ hx.self_of_nhds
  have hq1 : P.pow t ((k : 𝕜) + 1) = P.pow t (k : 𝕜) * t := by
    simpa using K.pow_add_int t (k : 𝕜) 1 hx0
  refine ((((((K.hasDerivAt_var h4.self_of_nhds).fun_mul H2).fun_mul H).mul_const
    ((k : 𝕜) + 1)⁻¹).fun_add (H3.const_mul (b * ((k : 𝕜) + 1)⁻¹))).fun_add
      ((H4.const_mul (e * h * n * ((k : 𝕜) + 1)⁻¹)).fun_neg)).congr_deriv ?_
  simp only [Function.comp, hq1]
  generalize I.ln (f * _) = v1
  generalize I.ln (1 + _ + _) = v2
  generalize Lis 2 _ = v3
  field_simp
  ring

/-- RUBI 8.8 #18, over ℝ. -/
theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.polyLog],
    fun E hE => rule20_holdsShapeF (PowerCalc.realWith E) (LogCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule20.heads])))
      (ln_one_sub_real E)⟩

/-- RUBI 8.8 #18, over ℂ off the branch cut of `ln(f (d + e x)^n)`. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  holdsFX_offCut_away (by decide) (by simp [Supported, rule20.heads, Heads.polyLog])
    (fun E _ => cutThin_mul_linear_pow (by decide) (by decide) (by decide) (by decide)
      (by simp [rule20]) (by simp [rule20]) (by simp [rule20]) (by decide) (by decide))
    fun E hE => rule20_holdsShapeF (Laws.offLog E).pow (LogCalc.offLog E)
      (PolyLogCalc.offLog (hE.single (by simp [rule20.heads]))) fun z hz =>
        ⟨one_sub_mem_slitPlane hz, (LogCalc.offLog E).ln _ (one_sub_mem_slitPlane hz)⟩

end

end OSR.Rubi.S8_8
