module

public import OSR.Rubi.C3.S3_5.Proofs2
public import OSR.Toolkit.BasePowers

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs for every exponent -/

namespace OSR.Rubi.S3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 3.5 #41 where the new integrand has a value. -/
def rule41_defined : CRule := {rule41 with
  id := rule41.id ++ "_defined"
  conditions := [.defined (Toolkit.Statements.power "u" "f")]}

theorem rule41_defined_linear [CharZero 𝕜] (L : Laws I P) (X : PowExp I P) :
    AntiderivRecHoldsF I P "x" rule41_defined.conditions rule41_defined.body rule41_defined.result
        rule41_defined.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule41_defined, rule41, Toolkit.Statements.power, Toolkit.Statements.expo,
      Toolkit.Statements.lp49LogSwap_v, CondF, DefinedF, evalF, Conds, CondVal, Doms, Dom, val,
      withHoles, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "f" = f, env "u" = u at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := And.intro hc hF
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [X _ _ h1, X _ _ h3]
  congr 1; ring

theorem rule41_defined_fractional_real : rule41_defined.HoldsF .real :=
    rule41_defined_linear Laws.real PowExp.real

theorem rule41_defined_fractional_complex : rule41_defined.HoldsF .complex :=
    rule41_defined_linear Laws.complex PowExp.complex

end OSR.Rubi.S3_5
