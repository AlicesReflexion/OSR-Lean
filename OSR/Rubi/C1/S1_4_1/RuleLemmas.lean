module

public import OSR.Rubi.C1.S1_4_1.Stated

@[expose] public section
noncomputable section

/-! # Section 1.4.1: lemmas about its own rules

The subject: where the result of rule 56 is defined.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Rubi.S1_1_1_1

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

/-- A nonzero d is necessary for the printed source multiplier to be defined,
even if its outer exponent is zero. -/
theorem r141c56_necessary (I : Interp K) (env : String → K) (hd : env "d" = 0) :
    ¬Defined I env S1_4_1.rule56.result := by
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  simp [S1_4_1.rule56, Defined, eval, im, hd]

end

end OSR.Rubi.S1_1_1_1
