module

public import OSR.Rubi.C5.S5_3_7.Stated2
public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-! # Rubi section 5.3.7: why conditions are necessary

A rule for an arbitrary function `u` asks that a function of `u` is differentiable (`osr1#differentiable`).
Here the converse is proved: if the rule without that condition holds, then the condition holds for every
`u` for which that function has a value on some open set.  The laws assumed hold over ℝ, where the
rule is proved.  No other module imports this one; `data/rule-notes.tsv` names the theorems. -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace OSR.Rubi.S5_3_7

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The condition of `rule69_differentiable` is exact: if `rule69` holds for `u`, so does the condition. -/
theorem rule69_differentiable_necessary (ac : ArctanCalc I) (K : PowerCalc I P)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivRecHoldsF I P "x" rule69.conditions rule69.body rule69.result rule69.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arctan (.fn "u" (.args [(.var "x")])))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctan (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rule69]) t (hN.mono fun v hv => by
    simp [rule69, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rule69, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
    DefinedSomewhere, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArgs, Defined, DefinedArgs] at hv ⊢
  exact (ac.arctan _ hv.2).differentiableAt.comp t h1.1.2.2.self_of_nhds

/-- The condition of `rule70_differentiable` is exact: if `rule70` holds for `u`, so does the condition. -/
theorem rule70_differentiable_necessary (ac : ArctanCalc I) (K : PowerCalc I P)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivRecHoldsF I P "x" rule70.conditions rule70.body rule70.result rule70.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rule70]) t (hN.mono fun v hv => by
    simp [rule70, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
      K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
    exact ⟨⟨hv.1.1, .inl hv.1.2⟩, hv.2⟩)).1
  simp [rule70, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
    DefinedSomewhere, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArgs, Defined, DefinedArgs, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
  exact (ac.arctan _ hv.2).differentiableAt.comp t (h1.1.2.2.self_of_nhds.fun_inv hv.1.2)

end OSR.Rubi.S5_3_7
