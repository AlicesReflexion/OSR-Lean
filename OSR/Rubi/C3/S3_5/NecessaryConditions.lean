module

public import OSR.Rubi.C3.S3_5.Stated2
public import OSR.Toolkit.ReadsDerivative
public import OSR.FractionalPower.Functions

@[expose] public section

/-! # Rubi section 3.5: why conditions are necessary

A rule for an arbitrary function `u` asks that a function of `u` is differentiable (`osr1#differentiable`).
Here the converse is proved: if the rule without that condition holds, then the condition holds for every
`u` for which that function has a value on some open set.  The laws assumed hold over ℝ, where the
rule is proved.  No other module imports this one; `data/rule-notes.tsv` names the theorems. -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace OSR.Rubi.S3_5

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The condition of `rule31_differentiable` is exact: if `rule31` holds for `u`, so does the condition. -/
theorem rule31_differentiable_necessary (lc : LogCalc I) (K : PowerCalc I P)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals)
    (env : String → 𝕜)
    (hsome : DefinedSomewhere I env "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  have h1 := (H env (by simp [rule31]) t (hN.mono fun v hv => by
    simp [rule31, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
      K.pow_neg_one] at hv ⊢
    exact hv)).1
  simp [rule31, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
    DefinedSomewhere, rd.dom] at h1
  have hv := hN.self_of_nhds
  simp [eval, evalArgs, Defined, DefinedArgs] at hv ⊢
  exact (lc.ln _ hv.2).differentiableAt.comp t h1.1.2.2.self_of_nhds

end OSR.Rubi.S3_5
