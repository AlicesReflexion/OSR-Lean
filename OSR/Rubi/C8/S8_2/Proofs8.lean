module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Rubi.C8.S8_2.Stated
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.HypergeometricIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 8.2: proofs (core v2 layout, docs/core-v2.md)

`FresnelS` and `FresnelC` of `d (a + b ln (c x^n))`, over ℝ. -/

namespace OSR.Rubi.S8_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 8.2 #51, in any interpretation with these laws. -/
theorem rule51_holdsF (K : PowerCalc I P)
    (L : LogCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  intro env hcs t hF
  simp [rule51, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hS.comp hu
  have ht := hasDerivAt_id' t
  refine ⟨⟨hn, hl⟩, fun Φ H1 => ⟨⟨hn, hl⟩, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #51, over ℝ. -/
theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads, Heads.fresnelS], fun E hE => rule51_holdsF (PowerCalc.realWith E) (LogCalc.realWith E)
    (IsFresnelS.real (by simp [rule51.heads]) hE)⟩

/-- RUBI 8.2 #52, in any interpretation with these laws. -/
theorem rule52_holdsF (K : PowerCalc I P)
    (L : LogCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule52.conditions rule52.body rule52.result rule52.integrals := by
  intro env hcs t hF
  simp [rule52, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hC.comp hu
  have ht := hasDerivAt_id' t
  refine ⟨⟨hn, hl⟩, fun Φ H1 => ⟨⟨hn, hl⟩, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #52, over ℝ. -/
theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads, Heads.fresnelC], fun E hE => rule52_holdsF (PowerCalc.realWith E) (LogCalc.realWith E)
    (IsFresnelC.real (by simp [rule52.heads]) hE)⟩

/-- RUBI 8.2 #54, in any interpretation with these laws. -/
theorem rule54_holdsF (K : PowerCalc I P)
    (L : LogCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  intro env hcs t hF
  simp [rule54, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hS.comp hu
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m := ‹_›
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hq (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_scale1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 := K.pow_add_one m (K.ne_zero _ _ hq.self_of_nhds)
  refine ⟨⟨hq, hn, hl⟩, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1]
  field_simp
  ring

/-- RUBI 8.2 #54, over ℝ. -/
theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads, Heads.fresnelS], fun E hE => rule54_holdsF (PowerCalc.realWith E) (LogCalc.realWith E)
    (IsFresnelS.real (by simp [rule54.heads]) hE)⟩

/-- RUBI 8.2 #55, in any interpretation with these laws. -/
theorem rule55_holdsF (K : PowerCalc I P)
    (L : LogCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  intro env hcs t hF
  simp [rule55, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hC.comp hu
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m := ‹_›
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hq (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_scale1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 := K.pow_add_one m (K.ne_zero _ _ hq.self_of_nhds)
  refine ⟨⟨hq, hn, hl⟩, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1]
  field_simp
  ring

/-- RUBI 8.2 #55, over ℝ. -/
theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads, Heads.fresnelC], fun E hE => rule55_holdsF (PowerCalc.realWith E) (LogCalc.realWith E)
    (IsFresnelC.real (by simp [rule55.heads]) hE)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule51` over ℂ, off the branch cuts. -/
theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule51.heads, Heads.fresnelS])
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule51]) (by simp [rule51])
      (by decide) (by decide))
    fun E hE => let H := IsFresnelS.complex (by simp [rule51.heads]) hE
      rule51_holdsF (Laws.offLog E).pow (LogCalc.offLog E) ⟨H.head, H.dom, H.deriv⟩

/-- `rule52` over ℂ, off the branch cuts. -/
theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule52.heads, Heads.fresnelC])
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule52]) (by simp [rule52])
      (by decide) (by decide))
    fun E hE => let L := Laws.offLog E
      let H := IsFresnelC.complex (by simp [rule52.heads]) hE
      rule52_holdsF L.pow (LogCalc.offLog E) ⟨H.head, H.dom, H.deriv⟩

/-- `rule54` over ℂ, off the branch cuts. -/
theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule54.heads, Heads.fresnelS])
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule54]) (by simp [rule54])
      (by decide) (by decide))
    fun E hE => let L := Laws.offLog E
      let H := IsFresnelS.complex (by simp [rule54.heads]) hE
      rule54_holdsF L.pow (LogCalc.offLog E) ⟨H.head, H.dom, H.deriv⟩

/-- `rule55` over ℂ, off the branch cuts. -/
theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule55.heads, Heads.fresnelC])
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule55]) (by simp [rule55])
      (by decide) (by decide))
    fun E hE => let L := Laws.offLog E
      let H := IsFresnelC.complex (by simp [rule55.heads]) hE
      rule55_holdsF L.pow (LogCalc.offLog E) ⟨H.head, H.dom, H.deriv⟩

end

end OSR.Rubi.S8_2
