module

public import OSR.Rubi.C8.S8_8.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLogArcs
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.BranchCutPoints
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.BranchCutPolyLog

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: proofs (core v2 layout, docs/core-v2.md)

By parts with a polynomial and a logarithm; the rules leave out the point where `a + b x = 0`. -/

namespace OSR.Rubi.S8_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 8.8 #23, in any interpretation with these laws. -/
theorem rule21_holdsShapeF [CharZero 𝕜] (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis)
    (hone : ∀ z ∈ DLis, I.lnDefined (1 - z)) (hln : ∀ z, I.lnDefined z → HasDerivAt I.ln z⁻¹ z)
    (hne : ∀ z, I.lnDefined z → z ≠ 0) : rule21.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "b") (.int 0)) (by simp [rule21])
    simpa [rule21, DefinedF, evalF] using eventually_ne_zero_linear (env "a") hb t
  refine antiderivSharedHoldsF_away.2 fun env hcs t hF Φ hΦ => ?_
  simp [NearAway, rule21, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head,
    pl.dom, K.pow_neg_one, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere,
    I.toInt?_eq] at hcs hF hΦ ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "n" = n at *
  obtain ⟨-, -, hf, -, -, hc, hb⟩ := hcs
  obtain ⟨⟨⟨hPx, hu, hl⟩, hD⟩, hz⟩ := hF
  obtain ⟨H1, H2, H3⟩ := hΦ
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ hone _ h
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have h3 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) :=
    hu.mono fun x h => .inl (K.ne_zero _ _ h)
  refine ⟨by from_hyps, by from_hyps, ?_⟩
  have hz0 : a + b * t ≠ 0 := hz.self_of_nhds
  have hu0 := K.ne_zero _ _ hu.self_of_nhds
  have hw := right_ne_zero_of_mul (hne _ hl.self_of_nhds)
  have H4 := pl.comp (s := 1) (w := fun x => c * (a + b * x)) (ρ := b * (a + b * t)⁻¹)
    hD.self_of_nhds (mul_ne_zero hc hz0)
    (((hasDerivAt_add_mul a b t).const_mul c).congr_deriv (by field_simp))
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, ← e1] at H4
  have H5 := (hln _ hl.self_of_nhds).comp t ((K.hasDerivAt_comp' (f := fun x => d + e * x)
    hu.self_of_nhds (hasDerivAt_add_mul d e t)).const_mul f)
  have H5 : HasDerivAt (fun x => I.ln (f * P.pow (d + e * x) n)) (n * e * (d + e * t)⁻¹) t :=
    H5.congr_deriv (by field_simp)
  refine ((((H1.fun_mul ((H5.const_mul h).const_add g)).fun_mul H4).fun_add
    (H2.const_mul b)).fun_add (H3.const_mul (e * h * n)).fun_neg).congr_deriv ?_
  ring

/-- RUBI 8.8 #23, over ℝ. -/
theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads, Heads.polyLog, Heads.polyQ],
    fun E hE => rule21_holdsShapeF (PowerCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule21.heads])))
      (fun z hz => show 0 < 1 - z from by linarith [show z < 1 from hz])
      (fun z hz => Real.hasDerivAt_log (show 0 < z from hz).ne')
      fun z hz => (show 0 < z from hz).ne'⟩

/-- RUBI 8.8 #23, over ℂ off the branch cut of `ln(f (d + e x)^n)`. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_offCut_away (by decide) (by simp [Supported, rule21.heads, Heads.polyLog, Heads.polyQ])
    (fun E _ => cutThin_mul_linear_pow (by decide) (by decide) (by decide) (by decide)
      (by simp [rule21]) (by simp [rule21]) (by simp [rule21]) (by decide) (by decide))
    fun E hE => rule21_holdsShapeF (Laws.offLog E).pow
      (PolyLogCalc.offLog (hE.single (by simp [rule21.heads]))) (fun _ hz => one_sub_mem_slitPlane hz)
      (LogCalc.offLog E).ln fun _ hz => Complex.slitPlane_ne_zero hz

/-- RUBI 8.8 #19, in any interpretation with these laws. -/
theorem rule22_holdsF [CharZero 𝕜] (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  intro env hcs t hF
  simp [rule22, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, recEnv, pl.head,
    pl.dom, K.pow_neg_one, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere,
    I.toInt?_eq] at hcs hF ⊢
  generalize env "c" = c, env "e" = e, env "g" = g, env "h" = h, env "m" = m at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, ⟨⟨hP, hC⟩, -⟩, -, -, -⟩ := hcs
  obtain ⟨⟨⟨hm, hPx⟩, hl⟩, hD⟩ := hF
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hm.mono fun x h => K.ne_zero _ _ h
  have h1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := hx.mono fun _ => .inl
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined x (-(k : 𝕜) + -1) := hx.mono fun x h => by
    simpa using K.int_defined x (-k + -1) h
  refine ⟨by from_hyps, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.const_mul _).fun_add H2).congr_deriv ?_
  have ht := hx.self_of_nhds
  have e1 : P.pow t (k : 𝕜) * P.pow t (-(k : 𝕜) + -1) = t⁻¹ := by
    rw [show (-(k : 𝕜) + -1) = ((-k + -1 : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int,
      ← zpow_add₀ ht, show k + (-k + -1) = -1 by ring, zpow_neg_one]
  linear_combination -(I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "Px" [v]] [-(k : 𝕜) + -1] *
    (g + h * I.ln (1 + e * t)) * Lis 2 (c * t)) * e1

/-- RUBI 8.8 #19, over ℝ. -/
theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads, Heads.polyLog, Heads.polyQ, Heads.coefficient],
    fun E hE => rule22_holdsF (PowerCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule22.heads])))⟩

/-- RUBI 8.8 #19, over ℂ. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads, Heads.polyLog, Heads.polyQ, Heads.coefficient],
    fun E hE => rule22_holdsF (PowerCalc.complexWith E)
      (PolyLogCalc.complex (hE.single (by simp [rule22.heads])))⟩

/-- RUBI 8.8 #24, in any interpretation with these laws. -/
theorem rule23_holdsShapeF [CharZero 𝕜] (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis)
    (hone : ∀ z ∈ DLis, I.lnDefined (1 - z)) (hln : ∀ z, I.lnDefined z → HasDerivAt I.ln z⁻¹ z)
    (hne : ∀ z, I.lnDefined z → z ≠ 0) : rule23.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "b") (.int 0)) (by simp [rule23])
    simpa [rule23, DefinedF, evalF] using eventually_ne_zero_linear (env "a") hb t
  refine antiderivSharedHoldsF_away.2 fun env hcs t hF Φ hΦ => ?_
  simp [NearAway, rule23, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head,
    pl.dom, K.pow_neg_one, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere,
    I.toInt?_eq] at hcs hF hΦ ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "n" = n, env "m" = m at *
  obtain ⟨-, -, -, -, hf, -, -, hc, hb⟩ := hcs
  obtain ⟨⟨⟨⟨hm, hPx⟩, hu, hl⟩, hD⟩, hz⟩ := hF
  obtain ⟨H1, H2, H3⟩ := hΦ
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ hone _ h
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have h3 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) :=
    hu.mono fun x h => .inl (K.ne_zero _ _ h)
  refine ⟨by from_hyps, by from_hyps, ?_⟩
  have hz0 : a + b * t ≠ 0 := hz.self_of_nhds
  have hu0 := K.ne_zero _ _ hu.self_of_nhds
  have hw := right_ne_zero_of_mul (hne _ hl.self_of_nhds)
  have H4 := pl.comp (s := 1) (w := fun x => c * (a + b * x)) (ρ := b * (a + b * t)⁻¹)
    hD.self_of_nhds (mul_ne_zero hc hz0)
    (((hasDerivAt_add_mul a b t).const_mul c).congr_deriv (by field_simp))
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, ← e1] at H4
  have H5 := (hln _ hl.self_of_nhds).comp t ((K.hasDerivAt_comp' (f := fun x => d + e * x)
    hu.self_of_nhds (hasDerivAt_add_mul d e t)).const_mul f)
  have H5 : HasDerivAt (fun x => I.ln (f * P.pow (d + e * x) n)) (n * e * (d + e * t)⁻¹) t :=
    H5.congr_deriv (by field_simp)
  refine ((((H1.fun_mul ((H5.const_mul h).const_add g)).fun_mul H4).fun_add
    (H2.const_mul b)).fun_add (H3.const_mul (e * h * n)).fun_neg).congr_deriv ?_
  ring

/-- RUBI 8.8 #24, over ℝ. -/
theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads, Heads.polyLog, Heads.polyQ],
    fun E hE => rule23_holdsShapeF (PowerCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule23.heads])))
      (fun z hz => show 0 < 1 - z from by linarith [show z < 1 from hz])
      (fun z hz => Real.hasDerivAt_log (show 0 < z from hz).ne')
      fun z hz => (show 0 < z from hz).ne'⟩

/-- RUBI 8.8 #24, over ℂ off the branch cut of `ln(f (d + e x)^n)`. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_offCut_away (by decide) (by simp [Supported, rule23.heads, Heads.polyLog, Heads.polyQ])
    (fun E _ => cutThin_mul_linear_pow (by decide) (by decide) (by decide) (by decide)
      (by simp [rule23]) (by simp [rule23]) (by simp [rule23]) (by decide) (by decide))
    fun E hE => rule23_holdsShapeF (Laws.offLog E).pow
      (PolyLogCalc.offLog (hE.single (by simp [rule23.heads]))) (fun _ hz => one_sub_mem_slitPlane hz)
      (LogCalc.offLog E).ln fun _ hz => Complex.slitPlane_ne_zero hz

end

end OSR.Rubi.S8_8
