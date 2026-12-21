module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_3.Stated
public import OSR.Rubi.C1.S1_1_1_4.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.IntegrationRec3

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #83 -/
def rubi4112r83 : CRule where
  id := "integration.rubi_4_1_12_r83"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "p", "m", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "p") (.int (-1))]
  priority := 1070
  description := "RUBI 4.1.12 #83"
  provenance := Statements.Helpers.integrationRec3_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:83" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#83"

/-- RUBI 4.1.12 #84 -/
def rubi4112r84 : CRule where
  id := "integration.rubi_4_1_12_r84"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:84"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "p", "m", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "p") (.int (-1))]
  priority := 1080
  description := "RUBI 4.1.12 #84"
  provenance := Statements.Helpers.integrationRec3_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:84" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#84"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem integrationRec3_iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem integrationRec3_iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem integrationRec3_iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem integrationRec3_iv3 : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem integrationRec3_iv4 : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem integrationRec3_ivm1 : intValue? (-1 : α) = some (-1) := by simpa using intValue?_intCast (α := α) (-1)

theorem integrationRec3_ivm2 : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem integrationRec3_ivm3 : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi1113r12_counterexample_real : ¬ Rubi.S1_1_1_3.listRule12_superseded.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" Rubi.S1_1_1_3.listRule12_superseded.conditions Rubi.S1_1_1_3.listRule12_superseded.body Rubi.S1_1_1_3.listRule12_superseded.result Rubi.S1_1_1_3.listRule12_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [Rubi.S1_1_1_3.listRule12_superseded, Cond.Holds, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_1_3.listRule12_superseded, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.S1_1_1_3.listRule12_superseded.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_1_3.listRule12_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_1_3.listRule12_superseded, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3, recEnv] at h <;> norm_num at h

theorem rubi1113r12_counterexample_complex : ¬ Rubi.S1_1_1_3.listRule12_superseded.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" Rubi.S1_1_1_3.listRule12_superseded.conditions Rubi.S1_1_1_3.listRule12_superseded.body Rubi.S1_1_1_3.listRule12_superseded.result Rubi.S1_1_1_3.listRule12_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [Rubi.S1_1_1_3.listRule12_superseded, Cond.Holds, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_1_3.listRule12_superseded, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.S1_1_1_3.listRule12_superseded.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_1_3.listRule12_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_1_3.listRule12_superseded, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3, recEnv] at h <;> norm_num at h

theorem rubi1114r38_counterexample_real : ¬ Rubi.S1_1_1_4.listRule38_superseded.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" Rubi.S1_1_1_4.listRule38_superseded.conditions Rubi.S1_1_1_4.listRule38_superseded.body Rubi.S1_1_1_4.listRule38_superseded.result Rubi.S1_1_1_4.listRule38_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℝ) (by simp [Rubi.S1_1_1_4.listRule38_superseded, Cond.Holds, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_1_4.listRule38_superseded, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.S1_1_1_4.listRule38_superseded.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_1_4.listRule38_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_1_4.listRule38_superseded, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3, recEnv] at h <;> norm_num at h

theorem rubi1114r38_counterexample_complex : ¬ Rubi.S1_1_1_4.listRule38_superseded.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" Rubi.S1_1_1_4.listRule38_superseded.conditions Rubi.S1_1_1_4.listRule38_superseded.body Rubi.S1_1_1_4.listRule38_superseded.result Rubi.S1_1_1_4.listRule38_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℂ) (by simp [Rubi.S1_1_1_4.listRule38_superseded, Cond.Holds, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_1_4.listRule38_superseded, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.S1_1_1_4.listRule38_superseded.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_1_4.listRule38_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_1_4.listRule38_superseded, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3, recEnv] at h <;> norm_num at h

theorem rubi4112r83_counterexample_real : ¬ rubi4112r83.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi4112r83.conditions rubi4112r83.body rubi4112r83.result rubi4112r83.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rubi4112r83, Cond.Holds, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rubi4112r83, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi4112r83.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rubi4112r83, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi4112r83, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3, recEnv] at h <;> norm_num at h

theorem rubi4112r83_counterexample_complex : ¬ rubi4112r83.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rubi4112r83.conditions rubi4112r83.body rubi4112r83.result rubi4112r83.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rubi4112r83, Cond.Holds, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rubi4112r83, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi4112r83.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rubi4112r83, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi4112r83, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3, recEnv] at h <;> norm_num at h

theorem rubi4112r84_counterexample_real : ¬ rubi4112r84.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi4112r84.conditions rubi4112r84.body rubi4112r84.result rubi4112r84.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rubi4112r84, Cond.Holds, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rubi4112r84, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi4112r84.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rubi4112r84, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi4112r84, Defined, eval, Interp.real, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3, recEnv] at h <;> norm_num at h

theorem rubi4112r84_counterexample_complex : ¬ rubi4112r84.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rubi4112r84.conditions rubi4112r84.body rubi4112r84.result rubi4112r84.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rubi4112r84, Cond.Holds, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rubi4112r84, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi4112r84.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rubi4112r84, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi4112r84, Defined, eval, Interp.complex, integrationRec3_iv0, integrationRec3_iv1, integrationRec3_iv2, integrationRec3_iv3, integrationRec3_iv4, integrationRec3_ivm1, integrationRec3_ivm2, integrationRec3_ivm3, recEnv] at h <;> norm_num at h

end

end OSR.Toolkit
