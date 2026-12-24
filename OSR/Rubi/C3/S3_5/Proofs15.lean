module

public import OSR.HeadSemantics
public import OSR.Rubi.C3.S3_5.Proofs2
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.LinearCombination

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

def rule41_defined.heads : List OSR.HeadSem := []

theorem rule41_defined_v2fractional_real :
    CRule.HoldsFX rule41_defined.heads rule41_defined .real :=
  ⟨by simp [Supported, rule41_defined.heads], fun E _ =>
    rule41_defined_linear (.realWith E) fun u q h => by
      change u ^ q = Real.exp (q * Real.log u)
      rw [Real.rpow_def_of_pos h, mul_comm]⟩

theorem rule41_defined_v2fractional_complex :
    CRule.HoldsFX rule41_defined.heads rule41_defined .complex :=
  ⟨by simp [Supported, rule41_defined.heads], fun E _ =>
    rule41_defined_linear (.complexWith E) fun u q h => by
      change u ^ q = Complex.exp (q * Complex.log u)
      rw [Complex.cpow_def_of_ne_zero h, mul_comm]⟩

end OSR.Rubi.S3_5
