module

public import OSR.Toolkit.LogarithmProducts
public import OSR.Rubi.C3.S3_2_3.Stated

@[expose] public section
noncomputable section

/-! # Section 3.2.3: lemmas about its own rules

The subject: the corrected form of rule 1 and its proportional factors.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus

def lp48LogProportional_repaired : CRule := {Rubi.S3_2_3.rule1 with id := Rubi.S3_2_3.rule1.id ++ "_nondegenerate",conditions := [_root_.OSR.Rubi.S3_2_3.determinantCondition,.int (Toolkit.Statements.lp48LogProportional_v "p")] ++ [domainCondition]}

end

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem factor_at (I : Interp K) (env : String → K) (z weight : K)
    (guards : ∀ g ∈ lp48LogProportional_repaired.conditions, g.Holds I env)
    (source : Defined I (weightedEnv env z weight) Statements.inputBase) :
    Defined I (weightedEnv env z weight) Statements.outputBase ∧
    eval I (weightedEnv env z weight) Statements.inputBase=eval I (weightedEnv env z weight) Statements.outputBase := by
  have det := guards lp48LogProportional_repaired.conditions[0] (by exact List.getElem_mem ..)
  have cond := guards lp48LogProportional_repaired.conditions[2] (by exact List.getElem_mem ..)
  simp [Rubi.S3_2_3.rule1,lp48LogProportional_repaired,Cond.Holds,Defined,eval] at det cond
  have rel : (env "a"+env "b"*z)*env "d"=env "b"*(env "c"+env "d"*z) := by
    linear_combination -det
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  rcases hr : I.toInt? (env "p") with _|p
  · simp [Defined,eval,weightedEnv,hr] at source
  rcases hq : I.toInt? (env "q") with _|q
  · simp [Defined,eval,weightedEnv,hq] at source
  have pe := (I.toInt?_eq _ _).1 hr
  have qe := (I.toInt?_eq _ _).1 hq
  have hs : I.toInt? (env "p"+env "q")=some (p+q) := (I.toInt?_eq _ _).2 (by rw [pe,qe];simp)
  have safe : env "d"≠0 ∨ p=0 := cond.imp_right (fun h => by exact_mod_cast (pe.symm.trans h))
  simp [Defined,eval,weightedEnv,hr,hq] at source
  have facts := lp48LogTransfer_factor _ _ _ _ (env "f") p q rel safe source.1 source.2
  simpa [Defined,eval,weightedEnv,hr,hq,hs,im,and_assoc] using facts

end

end OSR.Toolkit
