module

public import OSR.Rubi.C8.S8_4.Stated2
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.HypergeometricIntegrals
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.4: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation over ℂ with the power laws (`PowerCalc`),
`HypergeometricPFQ` (`PFQCalc`) and the integral function (`OddIntegral`, `EvenIntegral`). -/

namespace OSR.Rubi.S8_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {I : Interp ℂ} {P : PowerExt I}
  {F : Multiset ℂ → Multiset ℂ → ℂ → ℂ} {S : ℂ → ℂ} {γ : ℂ} {D : Set ℂ}

theorem rule3_holdsF (K : PowerCalc I P) (hc : PFQCalc I F)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = Complex.I) (hi' : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (oc : OddIntegral I F ⟨"rubi1", "SinIntegral"⟩ S Complex.I) :
    AntiderivHoldsUnderF I P "x" rule3.conditions rule3.body rule3.result := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, oc.head, oc.dom, hc.head3, hc.dom3, hi, hi',
    K.pow_neg_one, two_ne] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_of_closed_neg_one hF.self_of_nhds
  have h := hc.odd_over_x Complex.I (env "b") ht
  rw [← oc.eq] at h
  simpa using h

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rule4_near (K : PowerCalc I P) (hc : PFQCalc I F)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = Complex.I) (hi' : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (ec : EvenIntegral I F ⟨"rubi1", "CosIntegral"⟩ S Complex.I γ D)
    (env : String → ℂ) (t : ℂ) (hcs : ∀ c ∈ rule4.conditions, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule4.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule4.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule4.result)
        (evalF I P (Function.update env "x" t) rule4.body) t := by
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.head, ec.dom_iff, ec.gamma, ec.gamma_dom, hc.head3, hc.dom3, hi, hi',
    K.pow_neg_one, K.pow_two, two_ne] at hcs hF ⊢
  generalize env "b" = b at *
  refine ⟨⟨hD.mono ec.dom, hF.1.mono fun v hv => ec.dom _ hv⟩, ?_⟩
  have hbt := hF.1.self_of_nhds
  have h := hc.even_over_x Complex.I b γ (ec.ne_zero _ hD.self_of_nhds) hcs
    (ec.ln _ hD.self_of_nhds) (ec.ln _ hbt)
  rw [← ec.eq _ hbt] at h
  simpa using h

theorem rule4_nondegenerate_holdsF (K : PowerCalc I P) (hc : PFQCalc I F)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = Complex.I) (hi' : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (ec : EvenIntegral I F ⟨"rubi1", "CosIntegral"⟩ S Complex.I γ D) :
    AntiderivHoldsUnderF I P "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
      rule4_nondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [CondF, DefinedF, evalF] using hcs (.gt (.var "b") (.int 0)) (by simp [rule4_nondegenerate])
  refine rule4_near K hc hi hi' ec env t
    (fun c hc => hcs c (by
      simp only [rule4, rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rule4_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.dom_iff] at hcs hF
  generalize env "b" = b at *
  exact hF.1.mono fun v hv => (ec.pos _ v hpos hv).2

theorem supported_complex :
    Supported HeadSem.complex rule3.heads ∧ Supported HeadSem.complex rule4.heads := by
  simp [Supported, rule3.heads, rule4.heads, Heads.sinIntegral, Heads.cosIntegral,
    Heads.hypergeometricPFQ, Heads.eulerGamma, Heads.imaginaryUnit]

theorem imaginaryUnit_gives {E : Ext ℂ} {l : List HeadSem} (hl : Heads.imaginaryUnit ∈ l)
    (hE : E.Admits HeadSem.complex l) :
    E.head ⟨"nums1", "i"⟩ [] = Complex.I ∧ E.headDefined ⟨"nums1", "i"⟩ [] := by
  have h := hE Heads.imaginaryUnit hl _ rfl
  simp only [Ext.Gives, Heads.imaginaryUnit] at h
  exact ⟨(h []).1, (h []).2.2 rfl⟩

theorem oddIntegral_complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule3.heads) :
    OddIntegral (Interp.complex.withExt E) hypergeometricPFQ ⟨"rubi1", "SinIntegral"⟩
      Heads.complexSinIntegral Complex.I := by
  have h := hE Heads.sinIntegral (.tail _ (.head _)) _ rfl
  simp only [Ext.Gives, Heads.sinIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial,
    hypergeometricPFQ_laws.slope_odd Complex.hasDerivAt_exp Complex.exp_zero Complex.I_ne_zero
      (fun u => by
        rw [Complex.sin, eq_div_iff (by simp [Complex.I_ne_zero]), neg_mul, neg_mul,
          mul_comm u]
        linear_combination (Complex.exp (-(Complex.I * u)) - Complex.exp (Complex.I * u)) *
          Complex.I_sq)
      (by simp [Heads.complexSinIntegral, complexSlopeIntegral, ThirdParty.LeanDLMF.primitive])
      Heads.hasDerivAt_complexSinIntegral⟩

theorem evenIntegral_complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule4.heads) :
    EvenIntegral (Interp.complex.withExt E) hypergeometricPFQ ⟨"rubi1", "CosIntegral"⟩
      Heads.complexCosIntegral Complex.I Real.eulerMascheroniConstant Complex.slitPlane := by
  have h := hE Heads.cosIntegral (.tail _ (.head _)) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.tail _ (.head _)))) _ rfl
  simp only [Ext.Gives, Heads.cosIntegral, Heads.eulerGamma] at h hg
  refine ⟨.complex E, fun z => (h [z]).1, fun z => (h [z]).2, (hg []).1, (hg []).2.2 rfl,
    fun u _ => ?_⟩
  rw [Heads.complexCosIntegral, hypergeometricPFQ_laws.slope_even (c := Complex.I)
    Complex.hasDerivAt_exp Complex.exp_zero
    (fun u => by rw [Complex.cos, neg_mul, neg_mul, mul_comm u])
    (by simp [complexSlopeIntegral, ThirdParty.LeanDLMF.primitive])
    (hasDerivAt_complexSlopeIntegral Complex.differentiable_cos)]
  rfl

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨supported_complex.1, fun E hE => rule3_holdsF (PowerCalc.complexWith E)
    (.complex (.tail _ (.tail _ (.head _))) hE) (imaginaryUnit_gives (.head _) hE).1
    (imaginaryUnit_gives (.head _) hE).2 (oddIntegral_complex hE)⟩

theorem rule4_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule4_nondegenerate.heads rule4_nondegenerate .complex :=
  ⟨supported_complex.2, fun E hE => rule4_nondegenerate_holdsF (PowerCalc.complexWith E)
    (.complex (.tail _ (.tail _ (.head _))) hE) (imaginaryUnit_gives (.head _) hE).1
    (imaginaryUnit_gives (.head _) hE).2 (evenIntegral_complex hE)⟩

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule4]) supported_complex.2
    (fun E _ => cutThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  refine rule4_near (PowerCalc.complexWith E)
    (.complex (.tail _ (.tail _ (.head _))) hE) (imaginaryUnit_gives (.head _) hE).1
    (imaginaryUnit_gives (.head _) hE).2 (evenIntegral_complex hE) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalF, rule4] using hv (.var "x") (by simp [rule4])

end

end OSR.Rubi.S8_4
