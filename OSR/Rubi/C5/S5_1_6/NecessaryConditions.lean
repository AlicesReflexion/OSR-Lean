module

public import OSR.Rubi.C5.S5_1_6.Stated4
public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-! # Rubi section 5.1.6: why conditions are necessary

A rule for an arbitrary function `u` asks that a function of `u` is differentiable (`osr1#differentiable`).
Here the converse is proved: if the rule without that condition holds, then the condition holds for every
`u` for which that function has a value on some open set.  The laws assumed hold over ℂ, where the
rule is proved.  No other module imports this one; `data/rule-notes.tsv` names the theorems. -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace OSR.Rubi.S5_1_6

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The condition of `rule38_differentiable` is exact: if `rule38` holds for `u`, so does the condition. -/
theorem rule38_differentiable_necessary (ic : InvCalc I) (K : PowerCalc I P)
    (he : ∀ u, I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arcsin (.fn "u" (.args [(.var "x")])))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsin (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rule38]) t (hN.mono fun v hv => by
    simp [rule38, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rule38, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
    DefinedSomewhere, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArgs, Defined, DefinedArgs] at hv ⊢
  exact (ic.arcsin _ hv.2 (he _ hv.2)).differentiableAt.comp t h1.1.2.2.self_of_nhds

/-- The condition of `rule39_differentiable` is exact: if `rule39` holds for `u`, so does the condition. -/
theorem rule39_differentiable_necessary (ic : InvCalc I) (K : PowerCalc I P)
    (he : ∀ u, I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arccos (.fn "u" (.args [(.var "x")])))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arccos (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rule39]) t (hN.mono fun v hv => by
    simp [rule39, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rule39, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
    DefinedSomewhere, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArgs, Defined, DefinedArgs] at hv ⊢
  exact (ic.arccos _ ((ic.arccos_iff _).1 hv.2) (he _ hv.2)).differentiableAt.comp t h1.1.2.2.self_of_nhds

end OSR.Rubi.S5_1_6
