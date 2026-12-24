module

public import OSR.Rubi.C8.S8_8.Lemmas
public import OSR.Rubi.C8.S8_8.Stated
public import OSR.Toolkit.BranchCutPoints
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.ElementaryDerivatives
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: `PolyLog[2, c (a + b x)] / (d + e x)` (core v2 layout, docs/core-v2.md)

By parts, with `Li₂(z)' = -ln(1 - z)/z`.  The rule leaves out the point where `a + b x = 0`, and
over ℂ the cut of `ln(d + e x)`; for ℝ `rule13_corrected` has `ln |d + e x|`, and leaves out the point only. -/

namespace OSR.Rubi.S8_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The formula for a function `l` with `l(d + e x)' = e / (d + e x)`. -/
theorem hasDerivAt_ln_mul_polyLog [CharZero 𝕜] {l ln2 Li Φ : 𝕜 → 𝕜} {a b c d e t : 𝕜} (he : e ≠ 0)
    (hu : d + e * t ≠ 0) (hl : HasDerivAt l (d + e * t)⁻¹ (d + e * t))
    (hL : HasDerivAt (fun v => Li (c * (a + b * v))) (-(ln2 t * b * (a + b * t)⁻¹)) t)
    (hΦ : HasDerivAt Φ (l (d + e * t) * ln2 t * (a + b * t)⁻¹) t) :
    HasDerivAt (fun v => l (d + e * v) * Li (c * (a + b * v)) * e⁻¹ + b * e⁻¹ * Φ v)
      (Li (c * (a + b * t)) * (d + e * t)⁻¹) t := by
  have h1 := hl.comp t (((hasDerivAt_id' t).const_mul e).const_add d)
  refine (((h1.fun_mul hL).mul_const e⁻¹).fun_add (hΦ.const_mul (b * e⁻¹))).congr_deriv ?_
  simp only [Function.comp]
  field_simp
  ring

variable {I : Interp 𝕜} {P : PowerExt I} {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- `Li₂(c (a + b x))'`. -/
theorem hasDerivAt_polyLog_linear [CharZero 𝕜] (pl : PolyLogCalc I Lis DLis) {a b c t : 𝕜} (hc : c ≠ 0)
    (hz : a + b * t ≠ 0) (hD : c * (a + b * t) ∈ DLis) :
    HasDerivAt (fun v => Lis 2 (c * (a + b * v)))
      (-(I.ln (1 - c * (a + b * t)) * b * (a + b * t)⁻¹)) t := by
  have H := (pl.deriv 2 _ hD (mul_ne_zero hc hz)).comp t
    ((affine_deriv' (a := a) (b := b)).const_mul c)
  rw [show (2 : 𝕜) - 1 = 1 by norm_num, pl.one _ hD] at H
  refine H.congr_deriv ?_
  field_simp

/-- RUBI 8.8 #13 off the cut of `ln(d + e x)`, in any interpretation with these laws. -/
theorem rule13_holdsShapeF [CharZero 𝕜] (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis)
    (hone : ∀ z ∈ DLis, I.lnDefined (1 - z)) {Off : 𝕜 → Prop}
    (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u)
    (hln : ∀ z, Off z → I.lnDefined z ∧ z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z) :
    (rule13.offCut [.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))]).HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "b") (.int 0)) (by simp [rule13, CRule.offCut])
    simpa [rule13, CRule.offCut, DefinedF, evalF] using eventually_ne_zero_linear (env "a") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp only [NearAway, CRule.offCut, rule13, definedF_cutAway hP, evalF_cutAway] at hcs hF ⊢
  simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head,
    pl.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "c" = c, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have he : e ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) ∈ DLis := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have hO : ∀ᶠ x in 𝓝 t, Off (d + e * x) := ‹_›
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ hone _ h
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have h3 : ∀ᶠ x in 𝓝 t, I.lnDefined (d + e * x) := hO.mono fun x h => (hln _ h).1
  refine ⟨by from_hyps, fun Φ H3 => ⟨by from_hyps, ?_⟩⟩
  have hO' := hln _ hO.self_of_nhds
  rw [e1] at H3
  exact hasDerivAt_ln_mul_polyLog (ln2 := fun x => I.ln (1 - c * (a + b * x))) he
    hO'.2.1 hO'.2.2 (hasDerivAt_polyLog_linear pl hc hz.self_of_nhds hD.self_of_nhds) H3

/-- RUBI 8.8 #13, over ℂ off the branch cut of `ln(d + e x)`. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads, Heads.polyLog], fun E hE => ⟨cutThin_within (x := "x") (by decide)
      fun env hcs t _ e he => by
        obtain rfl := List.mem_singleton.1 he
        have h := ne_of_condF hcs "e" (by simp [rule13])
        exact (((Varies.var t).const_mul h).const_add (env "d")).congr fun v => by simp [evalF],
    rule13_holdsShapeF (PowerCalc.complexWith E)
      (PolyLogCalc.complex (hE.single (by simp [rule13.heads])))
      (fun z hz => (ln_one_sub_complex E z hz).1) half_complex
      fun z hz => ⟨Complex.slitPlane_ne_zero hz, Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩⟩⟩

/-- `rule13` for ℝ, with `ln |d + e x|` instead of `ln(d + e x)`. -/
def rule13_corrected : CRule := {rule13 with
  id := rule13.id ++ "_corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  offCutComplex := []}

noncomputable def rule13_corrected.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

theorem rule13_corrected_v2fractional_real :
    CRule.HoldsFX rule13_corrected.heads rule13_corrected .real := by
  refine ⟨by simp [Supported, rule13_corrected.heads, Heads.polyLog], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb := ne_of_condF hc "b" (by simp [rule13_corrected, rule13])
    simpa [rule13_corrected, rule13, DefinedF, evalF] using eventually_ne_zero_linear (env "a") hb t
  have K := PowerCalc.realWith E
  have pl := PolyLogCalc.real (E := E) (hE.single (by simp [rule13_corrected.heads]))
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule13_corrected, rule13, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv,
    pl.head, pl.dom, K.pow_neg_one, ln_abs_real, absDefined_real,
    lnDefined_abs_real] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "c" = c, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hc : c ≠ 0 := ‹_›
  have he : e ≠ 0 := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) < 1 := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have hu : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 := (‹∀ᶠ x in 𝓝 t, _ ∨ _› : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨
    (PowerExt.realWith E).powDefined (d + e * x) (-1)).mono fun x h => h.elim id fun h => K.ne_zero _ _ h
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, (Interp.real.withExt E).lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ (ln_one_sub_real E _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ (PowerExt.realWith E).powDefined (a + b * x) (-1) :=
    hz.mono fun _ => .inl
  refine ⟨by from_hyps, fun Φ H3 => ⟨by from_hyps, ?_⟩⟩
  rw [e1] at H3
  exact hasDerivAt_ln_mul_polyLog (l := Real.log)
    (ln2 := fun x => (Interp.real.withExt E).ln (1 - c * (a + b * x))) he
    hu.self_of_nhds (Real.hasDerivAt_log hu.self_of_nhds)
    (hasDerivAt_polyLog_linear pl hc hz.self_of_nhds hD.self_of_nhds) H3

end

end OSR.Rubi.S8_8
