module

public import OSR.Rubi.C7.S7_1_6.Stated4
public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-! # Rubi section 7.1.6: why conditions are necessary

A rule for an arbitrary function `u` asks that a function of `u` is differentiable (`osr1#differentiable`).
Here the converse is proved: if the rule without that condition holds, then the condition holds for every
`u` for which that function has a value on some open set.  The laws assumed hold over ℝ and ℂ, where the
rule is proved.  No other module imports this one; `data/rule-notes.tsv` names the theorems. -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace OSR.Rubi.S7_1_6

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The condition of `rule17_differentiable` is exact: if `rule17` holds for `u`, so does the condition. -/
theorem rule17_differentiable_necessary (ic : InvCalc I) (K : PowerCalc I P)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arcsinh (.fn "u" (.args [(.var "x")])))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsinh (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rule17]) t (hN.mono fun v hv => by
    simp [rule17, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rule17, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
    DefinedSomewhere, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArgs, Defined, DefinedArgs] at hv ⊢
  exact (ic.arcsinh _ hv.2).differentiableAt.comp t h1.1.2.2.self_of_nhds

end OSR.Rubi.S7_1_6
