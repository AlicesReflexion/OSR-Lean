module

public import OSR.Rubi.C3.S3_4.Proofs5
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: `Li₂(1 - p/q)`, off the branch cut of the logarithm over ℂ (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi.S3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.4 #30 over ℂ, off the branch cut of `ln(p/q)`, where `p/q` is not constant. -/
def rule1_nonconstant : CRule := {rule1 with
  id := rule1.id ++ "_nonconstant"
  conditions := rule1.conditions ++ onFunctions [Heads.nonconstantSymbol]
    [((.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1)))),
        (.pow (.app2 .mul (.fn "p" (.args [(.var "x")])) (.fn "q" (.args [(.var "x")]))) (.int (-1))))]
  offCutComplex := [(.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1))))]}

noncomputable def rule1_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.agree, OSR.Heads.nonconstant]

theorem rule1_nonconstant_v2fractional_complex : CRule.HoldsFX rule1_nonconstant.heads
    rule1_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule1_nonconstant.heads, Heads.polyQ, Heads.polyLog, Heads.derivative, Heads.agree, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have dn := readsNonconstant_complex (by simp [rule1_nonconstant.heads]) hE
      have hD := readsDerivative_complex (by simp [rule1_nonconstant.heads]) hE
      have ha := readsAgree_complex (by simp [rule1_nonconstant.heads]) hE
      have hpoly : ∀ f, (Interp.complex.withExt E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f :=
        fun f => hE Heads.polyQ (by simp [rule1_nonconstant.heads]) _ rfl [f] []
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule1_nonconstant, rule1, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
        evalFns, evalBodies, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, K.pow_neg_one, dn _, hD.val, hD.dom, ha _ _, hpoly] at hc ht he
      obtain ⟨-, -, ⟨-, pp, hp⟩, ⟨-, pq, hq⟩, -, -, -, nu⟩ := hc
      obtain ⟨-, ⟨dp, dq, q0⟩, u0⟩ := ht
      have q0 := q0.mono fun v h => h.elim id (K.ne_zero _ _)
      have u0 := u0.mono fun v (h : _ ≠ 0) => h
      have p0 := u0.mono fun v h => left_ne_zero_of_mul h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "p" [v] * ((Interp.complex.withExt E).ext.fn "q" [v])⁻¹) v := by
        filter_upwards [q0] with v hv
        have hp' : ∀ v, (Interp.complex.withExt E).ext.fn "p" [v] = pp.eval v := fun v => (hp v).2
        have hq' : ∀ v, (Interp.complex.withExt E).ext.fn "q" [v] = pq.eval v := fun v => (hq v).2
        simp only [hp', hq'] at hv ⊢
        exact (Polynomial.differentiableAt pp).fun_mul ((Polynomial.differentiableAt pq).fun_inv hv)
      have Nu := Filter.not_eventually.2 (nu t dp dq q0 dp dq p0 q0)
      subst he
      exact ⟨(dp.and (dq.and q0)).mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Du Nu).congr fun v => by simp [evalF, evalArgsF, K.pow_neg_one]⟩)
    fun E hE => antiderivHoldsUnderF_append (rule1_holdsF (Laws.offLog E).pow
      (PolyLogCalc.offLog (hE.single (by simp [rule1_nonconstant.heads])))
      (readsDerivative_complex (by simp [rule1_nonconstant.heads]) hE).offLog
      (readsAgree_complex (by simp [rule1_nonconstant.heads]) hE).offLog
      (fun f => hE Heads.polyQ (by simp [rule1_nonconstant.heads]) _ rfl [f] [])
      (fun z hz => ⟨(ln_offLog_polyLog z hz).1, (ln_offLog_polyLog z hz).2.1⟩)
      (Heads.differentiableAt_complexPolyLog 2 (.inr (by simp))))

end

end OSR.Rubi.S3_4
