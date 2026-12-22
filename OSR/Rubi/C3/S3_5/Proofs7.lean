module

public import OSR.Rubi.C3.S3_5.Stated3
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md)

By parts, with `Li₂(-e (F^(c (a + b x)))^n)`, over ℝ. -/

namespace OSR.Rubi.S3_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 3.5 #7, in any interpretation with these laws. -/
theorem rule14_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (B : ExpBase I P) (pl :
    PolyLogCalc I Lis DLis) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "e" = e, env "F" = F, env "c" = c, env "a" =
      a, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hg : g ≠ 0 := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hn : n ≠ 0 := ‹_›
  have hm : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) m := ‹_›
  have hm' : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + -1) :=
    defined_near K (-1) hm (by push_cast; rfl)
  have hF1 : ∀ᶠ x in 𝓝 t, P.powDefined F (c * (a + b * x)) := ‹_›
  have hF2 : ∀ᶠ x in 𝓝 t, P.powDefined (P.pow F (c * (a + b * x))) n := ‹_›
  obtain ⟨hl, -⟩ := B.of_deriv ((hasDerivAt_add_mul a b t).const_mul c) (mul_ne_zero hc hb) hF1
  have hL := B.ln_ne _ hl ‹_›
  have hD : ∀ᶠ x in 𝓝 t, -(e * P.pow (P.pow F (c * (a + b * x))) n) ∈ DLis :=
    ‹∀ᶠ x in 𝓝 t, I.lnDefined (1 + e * P.pow (P.pow F (c * (a + b * x))) n)›.mono fun x h => by
      simpa using hlD _ h
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hP := pl.hasDerivAt_exp_pow (d := -e) (s := 1) K A hl hF2.self_of_nhds
    (by simpa using hD.self_of_nhds)
  simp only [neg_mul] at hP
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, sub_neg_eq_add] at hP
  obtain ⟨-, H2⟩ := power_down K hm.self_of_nhds
  refine ((((H2.fun_mul hP).mul_const ((I.ln F)⁻¹ * (n⁻¹ * (c⁻¹ * b⁻¹)))).fun_neg).fun_add
    (H1.const_mul (g * m * ((I.ln F)⁻¹ * (n⁻¹ * (c⁻¹ * b⁻¹)))))).congr_deriv ?_
  field_simp
  ring

/-- RUBI 3.5 #7, over ℝ. -/
theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.polyLog],
    fun E hE => rule14_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (ExpBase.real E)
      (PolyLogCalc.real (hE.single (by simp [rule14.heads])))
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

end

end OSR.Rubi.S3_5
