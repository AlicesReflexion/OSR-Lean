module

public import OSR.Rubi.C8.S8_8.Proofs2
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.BranchCutPolyLog

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: a logarithm times a polylogarithm, off the branch cut of the logarithm over ℂ (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi.S8_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 8.8 #26 over ℂ, off the branch cut of `ln(w)`, where `w` is not constant. -/
def rule28_nonconstant : CRule := {rule28 with
  id := rule28.id ++ "_nonconstant"
  conditions := rule28.conditions ++ onFunctions [Heads.nonconstantSymbol]
    [((.fn "w" (.args [(.var "x")])),
        (.pow (.app2 .mul (.fn "w" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.int (-1))))]
  offCutComplex := [(.fn "w" (.args [(.var "x")]))]}

noncomputable def rule28_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule28_nonconstant_v2fractional_complex : CRule.HoldsFX rule28_nonconstant.heads
    rule28_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule28_nonconstant.heads, Heads.polyLog, Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have dn := readsNonconstant_complex (by simp [rule28_nonconstant.heads]) hE
      have hD := readsDerivative_complex (by simp [rule28_nonconstant.heads]) hE
      have dd := readsDifferentiable_complex (by simp [rule28_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule28_nonconstant, rule28, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
        evalFns, evalBodies, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, K.pow_neg_one, dn _, hD.val, hD.dom, dd _] at hc ht he
      obtain ⟨-, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨⟨⟨hv0, -, -⟩, hv, v0⟩, hw, w0⟩, -, -⟩ := ht
      have v0 := v0.mono fun v h => h.elim id (K.ne_zero _ _)
      have w0 := w0.mono fun v (h : _ ≠ 0) => h
      have Dw := hw.eventually_nhds.mono fun v h => dw v h
      have Nw := Filter.not_eventually.2 (nw t hw hv w0 v0)
      subst he
      exact ⟨hw.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Dw Nw).congr fun v => by simp [evalF, evalArgsF]⟩)
    fun E hE => antiderivRecHoldsF_append (rule28_holdsF (Laws.offLog E).pow
      (PolyLogCalc.offLog (hE.single (by simp [rule28_nonconstant.heads])))
      (readsDerivative_complex (by simp [rule28_nonconstant.heads]) hE).offLog
      (readsDifferentiable_complex (by simp [rule28_nonconstant.heads]) hE).offLog ln_offLog_polyLog)

end

end OSR.Rubi.S8_8
