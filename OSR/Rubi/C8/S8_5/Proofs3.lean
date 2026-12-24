module

public import OSR.Rubi.C8.S8_5.Stated2
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.HypergeometricIntegrals
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.5: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`),
`HypergeometricPFQ` (`PFQCalc`) and the integral function (`OddIntegral`, `EvenIntegral`). -/

namespace OSR.Rubi.S8_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {S : 𝕜 → 𝕜} {γ : 𝕜} {D : Set 𝕜}

theorem rule3_holdsF (K : PowerCalc I P) (hc : PFQCalc I F)
    (oc : OddIntegral I F ⟨"rubi1", "SinhIntegral"⟩ S 1) :
    AntiderivHoldsUnderF I P "x" rule3.conditions rule3.body rule3.result := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, oc.head, oc.dom, hc.head3, hc.dom3,
    K.pow_neg_one, two_ne] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_of_closed_neg_one hF.self_of_nhds
  have h := hc.odd_over_x 1 (env "b") ht
  rw [← oc.eq] at h
  simpa using h

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rule4_near (K : PowerCalc I P) (hc : PFQCalc I F)
    (ec : EvenIntegral I F ⟨"rubi1", "CoshIntegral"⟩ S 1 γ D)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rule4.conditions, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule4.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule4.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule4.result)
        (evalF I P (Function.update env "x" t) rule4.body) t := by
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.head, ec.dom_iff, ec.gamma, ec.gamma_dom, hc.head3, hc.dom3,
    K.pow_neg_one, K.pow_two, two_ne] at hcs hF ⊢
  generalize env "b" = b at *
  refine ⟨⟨hD.mono ec.dom, hF.1.mono fun v hv => ec.dom _ hv⟩, ?_⟩
  have hbt := hF.1.self_of_nhds
  have h := hc.even_over_x 1 b γ (ec.ne_zero _ hD.self_of_nhds) hcs
    (ec.ln _ hD.self_of_nhds) (ec.ln _ hbt)
  rw [← ec.eq _ hbt] at h
  simpa using h

theorem rule4_nondegenerate_holdsF (K : PowerCalc I P) (hc : PFQCalc I F)
    (ec : EvenIntegral I F ⟨"rubi1", "CoshIntegral"⟩ S 1 γ D) :
    AntiderivHoldsUnderF I P "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
      rule4_nondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [CondF, DefinedF, evalF] using hcs (.gt (.var "b") (.int 0)) (by simp [rule4_nondegenerate])
  refine rule4_near K hc ec env t
    (fun c hc => hcs c (by
      simp only [rule4, rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rule4_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.dom_iff] at hcs hF
  generalize env "b" = b at *
  exact hF.1.mono fun v hv => (ec.pos _ v hpos hv).2

theorem supported_real : Supported HeadSem.real rule3.heads ∧ Supported HeadSem.real rule4.heads := by
  simp [Supported, rule3.heads, rule4.heads, Heads.sinhIntegral, Heads.coshIntegral,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem supported_complex :
    Supported HeadSem.complex rule3.heads ∧ Supported HeadSem.complex rule4.heads := by
  simp [Supported, rule3.heads, rule4.heads, Heads.sinhIntegral, Heads.coshIntegral,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem oddIntegral_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule3.heads) :
    OddIntegral (Interp.real.withExt E) realHypergeometricPFQ ⟨"rubi1", "SinhIntegral"⟩
      Heads.realSinhIntegral 1 := by
  have h := hE Heads.sinhIntegral (.head _) _ rfl
  simp only [Ext.Gives, Heads.sinhIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial,
    realHypergeometricPFQ_laws.slope_odd Real.hasDerivAt_exp Real.exp_zero one_ne_zero
      (fun u => by rw [Real.sinh_eq]; simp) (by simp [Heads.realSinhIntegral, realSlopeIntegral])
      Heads.hasDerivAt_realSinhIntegral⟩

theorem oddIntegral_complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule3.heads) :
    OddIntegral (Interp.complex.withExt E) hypergeometricPFQ ⟨"rubi1", "SinhIntegral"⟩
      Heads.complexSinhIntegral 1 := by
  have h := hE Heads.sinhIntegral (.head _) _ rfl
  simp only [Ext.Gives, Heads.sinhIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial,
    hypergeometricPFQ_laws.slope_odd Complex.hasDerivAt_exp Complex.exp_zero one_ne_zero
      (fun u => by rw [Complex.sinh]; simp)
      (by simp [Heads.complexSinhIntegral, complexSlopeIntegral, ThirdParty.LeanDLMF.primitive])
      Heads.hasDerivAt_complexSinhIntegral⟩

theorem evenIntegral_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule4.heads) :
    EvenIntegral (Interp.real.withExt E) realHypergeometricPFQ ⟨"rubi1", "CoshIntegral"⟩
      Heads.realCoshIntegral 1 Real.eulerMascheroniConstant (Set.Ioi 0) := by
  have h := hE Heads.coshIntegral (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [Ext.Gives, Heads.coshIntegral, Heads.eulerGamma] at h hg
  refine ⟨.real E, fun z => (h [z]).1, fun z => (h [z]).2, (hg []).1, (hg []).2.2 rfl, fun u _ => ?_⟩
  rw [Heads.realCoshIntegral, realHypergeometricPFQ_laws.slope_even (c := 1) Real.hasDerivAt_exp
    Real.exp_zero (fun u => by rw [Real.cosh_eq]; simp) (by simp [realSlopeIntegral])
    (hasDerivAt_realSlopeIntegral Real.differentiable_cosh)]
  rfl

theorem evenIntegral_complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule4.heads) :
    EvenIntegral (Interp.complex.withExt E) hypergeometricPFQ ⟨"rubi1", "CoshIntegral"⟩
      Heads.complexCoshIntegral 1 Real.eulerMascheroniConstant Complex.slitPlane := by
  have h := hE Heads.coshIntegral (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [Ext.Gives, Heads.coshIntegral, Heads.eulerGamma] at h hg
  refine ⟨.complex E, fun z => (h [z]).1, fun z => (h [z]).2, (hg []).1, (hg []).2.2 rfl,
    fun u _ => ?_⟩
  rw [Heads.complexCoshIntegral, hypergeometricPFQ_laws.slope_even (c := 1) Complex.hasDerivAt_exp
    Complex.exp_zero (fun u => by rw [Complex.cosh]; simp)
    (by simp [complexSlopeIntegral, ThirdParty.LeanDLMF.primitive])
    (hasDerivAt_complexSlopeIntegral Complex.differentiable_cosh)]
  rfl

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨supported_real.1, fun E hE => rule3_holdsF (PowerCalc.realWith E) (.real (.tail _ (.head _)) hE)
    (oddIntegral_real hE)⟩

theorem rule4_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule4_nondegenerate.heads rule4_nondegenerate .real :=
  ⟨supported_real.2, fun E hE => rule4_nondegenerate_holdsF (PowerCalc.realWith E)
    (.real (.tail _ (.head _)) hE) (evenIntegral_real hE)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨supported_complex.1, fun E hE => rule3_holdsF (PowerCalc.complexWith E) (.complex (.tail _ (.head _)) hE)
    (oddIntegral_complex hE)⟩

theorem rule4_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule4_nondegenerate.heads rule4_nondegenerate .complex :=
  ⟨supported_complex.2, fun E hE => rule4_nondegenerate_holdsF (PowerCalc.complexWith E)
    (.complex (.tail _ (.head _)) hE) (evenIntegral_complex hE)⟩

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule4]) supported_complex.2
    (fun E _ => cutThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  refine rule4_near (PowerCalc.complexWith E)
    (.complex (.tail _ (.head _)) hE) (evenIntegral_complex hE) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalF, rule4] using hv (.var "x") (by simp [rule4])

end

end OSR.Rubi.S8_5
