module

public import OSR.Rubi.C7.S7_3_7.Stated2
public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-! # Rubi section 7.3.7: why conditions are necessary

A rule for an arbitrary function `u` asks that a function of `u` is differentiable (`osr1#differentiable`).
Here the converse is proved: if the rule without that condition holds, then the condition holds for every
`u` for which that function has a value on some open set.  The laws assumed hold over ℝ and ℂ, where the
rule is proved.  No other module imports this one; `data/rule-notes.tsv` names the theorems. -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace OSR.Rubi.S7_3_7

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The condition of `rule67_differentiable` is exact: if `rule67` holds for `u`, so does the condition. -/
theorem rule67_differentiable_necessary (ic : InvCalc I) (K : PowerCalc I P)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivRecHoldsF I P "x" rule67.conditions rule67.body rule67.result rule67.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arctanh (.fn "u" (.args [(.var "x")])))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctanh (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rule67]) t (hN.mono fun v hv => by
    simp [rule67, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rule67, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
    DefinedSomewhere, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArgs, Defined, DefinedArgs] at hv ⊢
  exact (ic.arctanh _ hv.2).differentiableAt.comp t h1.1.2.2.self_of_nhds

/-- The condition of `rule68_differentiable` is exact: if `rule68` holds for `u`, so does the condition. -/
theorem rule68_differentiable_necessary (ic : InvCalc I) (K : PowerCalc I P)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivRecHoldsF I P "x" rule68.conditions rule68.body rule68.result rule68.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rule68]) t (hN.mono fun v hv => by
    simp [rule68, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
      K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
    exact ⟨⟨hv.1.1, .inl hv.1.2⟩, hv.2⟩)).1
  simp [rule68, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
    DefinedSomewhere, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArgs, Defined, DefinedArgs, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
  exact (ic.arctanh _ hv.2).differentiableAt.comp t (h1.1.2.2.self_of_nhds.fun_inv hv.1.2)

end OSR.Rubi.S7_3_7
