module

public import OSR.Rubi.C3.S3_5.Proofs6
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.BranchCutPolyLog

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: `Li₂(1 - v)`, off the branch cut of the logarithm over ℂ (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi.S3_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.5 #33 over ℂ, off the branch cut of `ln(v)`, where `v` is not constant. -/
def rule1_nonconstant : CRule := {rule1 with
  id := rule1.id ++ "_nonconstant"
  conditions := rule1.conditions ++ onFunctions [Heads.nonconstantSymbol]
    [((.fn "v" (.args [(.var "x")])),
        (.pow (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))) (.int (-1))))]
  offCutComplex := [(.fn "v" (.args [(.var "x")]))]}

noncomputable def rule1_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.nonconstant]

theorem rule1_nonconstant_v2fractional_complex : CRule.HoldsFX rule1_nonconstant.heads
    rule1_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule1_nonconstant.heads, Heads.polyLog, Heads.derivative, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have dn := readsNonconstant_complex (by simp [rule1_nonconstant.heads]) hE
      have hD := readsDerivative_complex (by simp [rule1_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule1_nonconstant, rule1, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
        evalFns, evalBodies, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, K.pow_neg_one, dn _, hD.val, hD.dom] at hc ht he
      obtain ⟨-, -, nv⟩ := hc
      obtain ⟨⟨⟨-, -, Dv⟩, -, v1⟩, hv, v0⟩ := ht
      have v1 := v1.mono fun v h => h.elim id (K.ne_zero _ _)
      have v0 := v0.mono fun v (h : _ ≠ 0) => h
      have Nv := Filter.not_eventually.2 (nv t hv v0 v1)
      subst he
      exact ⟨hv.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Dv Nv).congr fun v => by simp [evalF, evalArgsF]⟩)
    fun E hE => antiderivHoldsUnderF_append (rule1_holdsF (Laws.offLog E).pow
      (PolyLogCalc.offLog (hE.single (by simp [rule1_nonconstant.heads])))
      (readsDerivative_complex (by simp [rule1_nonconstant.heads]) hE).offLog ln_offLog_polyLog)

/-- RUBI 3.5 #34 over ℂ, off the branch cuts of `ln(u)` and `ln(v)`, where neither is constant. -/
def rule2_nonconstant : CRule := {rule2 with
  id := rule2.id ++ "_nonconstant"
  conditions := rule2.conditions ++ onFunctions [Heads.nonconstantSymbol]
    [((.fn "u" (.args [(.var "x")])),
        (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))),
      ((.fn "v" (.args [(.var "x")])),
        (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [(.var "x")])), (.fn "v" (.args [(.var "x")]))]}

noncomputable def rule2_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule2_nonconstant_v2fractional_complex : CRule.HoldsFX rule2_nonconstant.heads
    rule2_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule2_nonconstant.heads, Heads.polyLog, Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have dn := readsNonconstant_complex (by simp [rule2_nonconstant.heads]) hE
      have hD := readsDerivative_complex (by simp [rule2_nonconstant.heads]) hE
      have dd := readsDifferentiable_complex (by simp [rule2_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule2_nonconstant, rule2, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
        evalFns, evalBodies, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, K.pow_neg_one, dn _, hD.val, hD.dom, dd _] at hc ht he
      obtain ⟨-, ⟨-, du⟩, -, ⟨-, nu⟩, -, nv⟩ := hc
      obtain ⟨⟨⟨hu, u0⟩, hv, v0⟩, ⟨-, -, Dv⟩, -, v1⟩ := ht
      have v1 := v1.mono fun v h => h.elim id (K.ne_zero _ _)
      have v0 := v0.mono fun v (h : _ ≠ 0) => h
      have u0 := u0.mono fun v (h : _ ≠ 0) => h
      have Du := hu.eventually_nhds.mono fun v h => du v h
      have Nu := Filter.not_eventually.2 (nu t hu hv u0 v0 v1)
      have Nv := Filter.not_eventually.2 (nv t hv hu hv u0 v0 v1)
      rcases he with rfl | rfl
      · exact ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Du Nu).congr fun v => by simp [evalF, evalArgsF]⟩
      · exact ⟨hv.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Dv Nv).congr fun v => by simp [evalF, evalArgsF]⟩)
    fun E hE => antiderivRecHoldsF_append (rule2_holdsF (Laws.offLog E).pow
      (PolyLogCalc.offLog (hE.single (by simp [rule2_nonconstant.heads])))
      (readsDerivative_complex (by simp [rule2_nonconstant.heads]) hE).offLog
      (readsDifferentiable_complex (by simp [rule2_nonconstant.heads]) hE).offLog ln_offLog_polyLog)

end

end OSR.Rubi.S3_5
