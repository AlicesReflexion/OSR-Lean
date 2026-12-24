module

public import OSR.Rubi.C7.S7_2_6.Stated4
public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-! # Rubi section 7.2.6: why conditions are necessary

A rule for an arbitrary function `u` asks that a function of `u` is differentiable (`osr1#differentiable`).
Here the converse is proved: if the rule without that condition holds, then the condition holds for every
`u` for which that function has a value on some open set.  The laws assumed hold over ℂ, where the
rule is proved.  No other module imports this one; `data/rule-notes.tsv` names the theorems. -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace OSR.Rubi.S7_2_6

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The condition of `rule22_differentiable` is exact: if `rule22` holds for `u`, so does the condition. -/
theorem rule22_differentiable_necessary (cc : CoshCalc I) (K : PowerCalc I P)
    (he : ∀ u, I.fnDefined .arccosh u → -1 + u ≠ 0)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arccosh (.fn "u" (.args [(.var "x")])))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arccosh (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rule22]) t (hN.mono fun v hv => by
    simp [rule22, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rule22, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
    DefinedSomewhere, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArgs, Defined, DefinedArgs] at hv ⊢
  exact (cc.arccosh _ hv.2 (he _ hv.2)).differentiableAt.comp t h1.1.2.2.self_of_nhds

end OSR.Rubi.S7_2_6
