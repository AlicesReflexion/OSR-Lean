module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Rubi.C3.S3_5.Stated3
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.ElementaryDerivatives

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

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule14` over ℂ, off the branch cuts. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule14.heads, Heads.polyLog])
    (fun E _ => cutThin_within (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have he' := ne_of_condF hcs "e" (by simp [rule14])
      have hc := ne_of_condF hcs "c" (by simp [rule14])
      have hb := ne_of_condF hcs "b" (by simp [rule14])
      have hn := ne_of_condF hcs "n" (by simp [rule14])
      have hF1 : env "F" ≠ 1 := by
        have := hcs (.ne (.var "F") (.int 1)) (by simp [rule14])
        simpa [CondF, DefinedF, evalF] using this
      have h1 : ∀ᶠ v in 𝓝 t, env "F" ∈ Complex.slitPlane ∨
          (env "F" ≠ 0 ∧ ∃ k : ℤ, env "c" * (env "a" + env "b" * v) = k) :=
        (hF (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (by decide)).mono fun v hv => by
          simpa [evalF, PowerExt.complexWith] using hv.2.2.resolve_left (by simp [Expr.closed])
      have h2 := (((Varies.var t).const_mul hb).const_add (env "a")).const_mul hc
      exact ((((h2.const_pow hF1 h1).pow hn (by
        simpa [evalF, PowerExt.complexWith] using (powDefined_of_definedF (n := "n") (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (by decide) (hF _ (by decide))))).const_mul he').const_add
          1).congr fun v => by simp [evalF, PowerExt.complexWith])
    fun E hE => rule14_holdsF (Laws.offLog E).pow (Laws.offLog E).alg (ExpBase.offLog E)
      (PolyLogCalc.offLog (hE.single (by simp [rule14.heads]))) one_sub_mem_polyLogPlane

end

end OSR.Rubi.S3_5
