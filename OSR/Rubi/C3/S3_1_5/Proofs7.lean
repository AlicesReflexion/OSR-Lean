module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.BranchCutShapes
public import OSR.Rubi.C3.S3_1_5.Stated3
public import OSR.Toolkit.ExcludedArguments
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md)

By parts, with `Liₖ(e x^q)` and a power of `a + b ln(c x^n)`.  Over ℂ the integrand is also defined
where the argument of the logarithm is on its branch cut; the proofs over ℂ leave those points out.
-/

namespace OSR.Rubi.S3_1_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 3.1.5 #32, in any interpretation with these laws. -/
theorem rule46_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (L : LogCalc I) (pl :
    PolyLogCalc I Lis DLis) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  intro env hcs t hF
  simp [rule46, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" =
      c, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hm : m ≠ 0 := ‹_›
  have hx : ∀ᶠ x in 𝓝 t, P.powDefined x m := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, -(d * f * P.pow x m) ∈ DLis :=
    ‹∀ᶠ x in 𝓝 t, I.lnDefined (d * (e + f * P.pow x m))›.mono fun x h => by
      have := hlD _ h
      rwa [show 1 - d * (e + f * P.pow x m) = -(d * f * P.pow x m) by
        linear_combination -‹d * e = 1›] at this
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) p := ‹_›
  have hp' := defined_near K (-1) hp (p := p + -1) (by push_cast; rfl)
  have ht := K.ne_zero _ _ hx.self_of_nhds
  have hU := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hu := hasDerivAt_log_arg K L (a := a) (b := b) (d := 1) hn.self_of_nhds hl.self_of_nhds
  simp only [one_mul] at hu
  have H2 := K.hasDerivAt_comp (f := fun v => a + b * I.ln (c * P.pow v n)) hp.self_of_nhds hu
  have hL := pl.hasDerivAt_pow (e := -(d * f)) (s := 1) K hx.self_of_nhds
    (by simpa using hD.self_of_nhds) (A.ne_zero _ _ hx.self_of_nhds)
  simp only [neg_mul] at hL
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, show 1 - -(d * f * P.pow t m) =
    d * (e + f * P.pow t m) by linear_combination -‹d * e = 1›] at hL
  refine ((((hL.fun_mul H2).mul_const m⁻¹).fun_neg).fun_add
    (H1.const_mul (b * n * p * m⁻¹))).congr_deriv ?_
  rw [sub_eq_add_neg p 1]
  field_simp
  ring

/-- RUBI 3.1.5 #32, over ℝ. -/
theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads, Heads.polyLog],
    fun E hE => rule46_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (LogCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule46.heads])))
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 3.1.5 #36, in any interpretation with these laws. -/
theorem rule53_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (L : LogCalc I) (pl :
    PolyLogCalc I Lis DLis) :
    AntiderivRecHoldsF I P "x" rule53.conditions rule53.body rule53.result rule53.integrals := by
  intro env hcs t hF
  simp [rule53, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    I.toInt?_eq] at hcs hF ⊢
  generalize env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" =
      n at *
  casesm* _ ∧ _
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined x q := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, e * P.pow x q ∈ DLis := ‹_›
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := hasDerivAt_log_arg K L (a := a) (b := b) (d := 1) hn.self_of_nhds hl.self_of_nhds
  simp only [one_mul] at hu
  have hL := pl.hasDerivAt_pow (s := k + -1) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  refine ⟨by from_hyps, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  have H3 := (hasDerivAt_id' t).fun_mul hL
  refine (((((((hasDerivAt_id' t).const_mul (b * n)).fun_mul hL).fun_neg).fun_add
    (H3.fun_mul hu)).fun_add (H1.const_mul (b * n * q))).fun_add
      ((H2.const_mul q).fun_neg)).congr_deriv ?_
  field_simp
  ring

/-- RUBI 3.1.5 #36, over ℝ. -/
theorem rule53_v2fractional_real : CRule.HoldsFX rule53.heads rule53 .real :=
  ⟨by simp [Supported, rule53.heads, Heads.polyLog],
    fun E hE => rule53_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (LogCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule53.heads])))⟩

/-- RUBI 3.1.5 #40 with the added condition, in any interpretation with these laws. -/
theorem rule57_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (L : LogCalc
    I) (pl : PolyLogCalc I Lis DLis) :
    AntiderivRecHoldsF I P "x" rule57_nondegenerate.conditions rule57_nondegenerate.body
        rule57_nondegenerate.result rule57_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule57_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv,
    pl.head, pl.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" =
      b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined x q := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, e * P.pow x q ∈ DLis := ‹_›
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := hasDerivAt_log_arg K L (a := a) (b := b) (d := 1) hn.self_of_nhds hl.self_of_nhds
  simp only [one_mul] at hu
  have hL := pl.hasDerivAt_pow (s := k + -1) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) m := ‹_›
  have hp' : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    defined_near K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  have hx := right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hdt : HasDerivAt (fun v => d * v) d t := by simpa using (hasDerivAt_id' t).const_mul d
  have D1 := K.hasDerivAt_comp' (f := fun v => d * v) hp'.self_of_nhds hdt
  have hP1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) := by
    simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp.self_of_nhds)
  refine (((((((D1.const_mul (b * n)).fun_mul hL).mul_const (((m + 1) ^ 2)⁻¹ *
      d⁻¹)).fun_neg).fun_add
    (((D1.fun_mul hL).fun_mul hu).mul_const ((m + 1)⁻¹ * d⁻¹))).fun_add
      (H1.const_mul (b * n * q * ((m + 1) ^ 2)⁻¹))).fun_add
        ((H2.const_mul (q * (m + 1)⁻¹)).fun_neg)).congr_deriv ?_
  rw [hP1]
  field_simp
  ring

/-- RUBI 3.1.5 #40 with the added condition, over ℝ. -/
theorem rule57_nondegenerate_v2fractional_real : CRule.HoldsFX rule57_nondegenerate.heads
    rule57_nondegenerate .real :=
  ⟨by simp [Supported, rule57_nondegenerate.heads, rule57.heads, Heads.polyLog],
    fun E hE => rule57_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
        (LogCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule57_nondegenerate.heads, rule57.heads])))⟩

/-- RUBI 3.1.5 #40 with the added condition, over ℂ off the branch cut of `ln(c x^n)`. -/
theorem rule57_nondegenerate_v2fractional_complex : CRule.HoldsFX rule57_nondegenerate.heads
    rule57_nondegenerate .complex :=
  holdsFX_offCut (by decide)
    (by simp [Supported, rule57_nondegenerate.heads, rule57.heads, Heads.polyLog])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E hE => rule57_nondegenerate_holdsF (Laws.offLog E).pow (Laws.offLog E).alg
      (LogCalc.offLog E)
      (PolyLogCalc.offLog (hE.single (by simp [rule57_nondegenerate.heads, rule57.heads])))

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule46` over ℂ, off the branch cuts. -/
theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule46.heads, Heads.polyLog])
    (fun E _ => cutThin_within (x := "x") (by decide) fun env hcs t hF e he => by
      have hd := ne_of_condF hcs "d" (by simp [rule46])
      have hf := ne_of_condF hcs "f" (by simp [rule46])
      have hm := ne_of_condF hcs "m" (by simp [rule46])
      have hc := ne_of_condF hcs "c" (by simp [rule46])
      have hn := ne_of_condF hcs "n" (by simp [rule46])
      rcases List.mem_pair.1 he with rfl | rfl
      · exact ((((((Varies.var t).pow hm (by simpa [evalF] using (powDefined_of_definedF (n := "m")
          (.var "x") (by decide) (hF _ (by decide))))).const_mul
          hf).const_add (env "e")).const_mul hd).congr fun v => by simp [evalF,
              PowerExt.complexWith])
      · exact varies_mul_pow (by decide) (by decide) hc hn (hF _ (by decide)))
    fun E hE => rule46_holdsF (Laws.offLog E).pow (Laws.offLog E).alg (LogCalc.offLog E)
      (PolyLogCalc.offLog (hE.single (by simp [rule46.heads]))) one_sub_mem_polyLogPlane

/-- `rule53` over ℂ, off the branch cuts. -/
theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule53.heads, Heads.polyLog])
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule53]) (by simp [rule53])
      (by decide) (by decide))
    fun E hE => rule53_holdsF (Laws.offLog E).pow (Laws.offLog E).alg (LogCalc.offLog E)
      (PolyLogCalc.offLog (hE.single (by simp [rule53.heads])))

end

end OSR.Rubi.S3_1_5
