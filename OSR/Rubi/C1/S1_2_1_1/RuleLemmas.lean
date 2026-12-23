module

public import OSR.Toolkit.TrinomialProducts
public import OSR.Rubi.C1.S1_2_1_1.Stated

@[expose] public section
noncomputable section

/-! # Section 1.2.1.1: lemmas about its own rules

The subject: what a defined result of rule 1 implies.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus
variable {K : Type} [NontriviallyNormedField K]

theorem pole (I : Interp K) (env : String → K)
    (hd : Defined I env Rubi.S1_2_1_1.rule1.result) : env "c" ≠ 0 ∨ env "p" = 0 := by
  by_cases hc : env "c"=0
  · right
    cases hp : I.toInt? (env "p") with
    | none => simp [Rubi.S1_2_1_1.rule1,Defined,eval,toInt_neg_one,hp] at hd
    | some j =>
      have v := (I.toInt?_eq _ _).1 hp
      by_cases hj : j=0
      · simpa [hj] using v
      · simp [Rubi.S1_2_1_1.rule1,Defined,eval,toInt_neg_one,hp,hc,zero_zpow _ hj] at hd
  · exact Or.inl hc

theorem r1211c1_necessary (I : Interp K) (env : String → K) :
    Defined I env Rubi.S1_2_1_1.rule1.result → env "c" ≠ 0 ∨ env "p" = 0 := pole I env

end

end OSR.Toolkit
