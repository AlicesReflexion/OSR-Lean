module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.IntegrationRec120

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.4.1 #11 -/
def rubi1141r11 : CRule where
  id := "integration.rubi_1_1_4_1_r11"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "j", "n"]
  conditions := [.gt (.var "j") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))]
  priority := 9507
  description := "RUBI 1.1.4.1 #11"
  provenance := Statements.Helpers.integrationRec120_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:11" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p.m#11"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem integrationRec120_iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem integrationRec120_iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem integrationRec120_iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem integrationRec120_iv3 : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem integrationRec120_iv4 : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem integrationRec120_ivm1 : intValue? (-1 : α) = some (-1) := by simpa using intValue?_intCast (α := α) (-1)

theorem integrationRec120_ivm2 : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem integrationRec120_ivm3 : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

theorem integrationRec120_ivm4 : intValue? (-4 : α) = some (-4) := by simpa using intValue?_intCast (α := α) (-4)

theorem integrationRec120_ivm5 : intValue? (-5 : α) = some (-5) := by simpa using intValue?_intCast (α := α) (-5)

theorem integrationRec120_ivm6 : intValue? (-6 : α) = some (-6) := by simpa using intValue?_intCast (α := α) (-6)

theorem integrationRec120_ivm7 : intValue? (-7 : α) = some (-7) := by simpa using intValue?_intCast (α := α) (-7)

theorem integrationRec120_ivm8 : intValue? (-8 : α) = some (-8) := by simpa using intValue?_intCast (α := α) (-8)

theorem integrationRec120_ivm9 : intValue? (-9 : α) = some (-9) := by simpa using intValue?_intCast (α := α) (-9)

theorem integrationRec120_ivm10 : intValue? (-10 : α) = some (-10) := by simpa using intValue?_intCast (α := α) (-10)

theorem integrationRec120_ivm11 : intValue? (-11 : α) = some (-11) := by simpa using intValue?_intCast (α := α) (-11)

theorem integrationRec120_ivm12 : intValue? (-12 : α) = some (-12) := by simpa using intValue?_intCast (α := α) (-12)

theorem integrationRec120_ivnat (n : ℕ) [n.AtLeastTwo] : intValue? (OfNat.ofNat n : α) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n : ℤ)

theorem integrationRec120_ivneg (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(OfNat.ofNat n : α)) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n : ℤ))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi1141r11_counterexample_real : ¬ rubi1141r11.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi1141r11.conditions rubi1141r11.body rubi1141r11.result rubi1141r11.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" then 1 else 0) (0 : ℝ) (by simp [rubi1141r11, Cond.Holds, Defined, eval, Interp.real, integrationRec120_iv0, integrationRec120_iv1, integrationRec120_iv2, integrationRec120_iv3, integrationRec120_iv4, integrationRec120_ivm1, integrationRec120_ivm2, integrationRec120_ivm3, integrationRec120_ivm4, integrationRec120_ivm5, integrationRec120_ivm6, integrationRec120_ivm7, integrationRec120_ivm8, integrationRec120_ivm9, integrationRec120_ivm10, integrationRec120_ivm11, integrationRec120_ivm12, integrationRec120_ivnat, integrationRec120_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact integrationRec120_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, integrationRec120_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact integrationRec120_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact integrationRec120_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rubi1141r11, Defined, eval, Interp.real, integrationRec120_iv0, integrationRec120_iv1, integrationRec120_iv2, integrationRec120_iv3, integrationRec120_iv4, integrationRec120_ivm1, integrationRec120_ivm2, integrationRec120_ivm3, integrationRec120_ivm4, integrationRec120_ivm5, integrationRec120_ivm6, integrationRec120_ivm7, integrationRec120_ivm8, integrationRec120_ivm9, integrationRec120_ivm10, integrationRec120_ivm11, integrationRec120_ivm12, integrationRec120_ivnat, integrationRec120_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact integrationRec120_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, integrationRec120_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact integrationRec120_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact integrationRec120_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rubi1141r11.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then 1 else 0) "x" (0 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rubi1141r11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi1141r11, Defined, eval, Interp.real, integrationRec120_iv0, integrationRec120_iv1, integrationRec120_iv2, integrationRec120_iv3, integrationRec120_iv4, integrationRec120_ivm1, integrationRec120_ivm2, integrationRec120_ivm3, integrationRec120_ivm4, integrationRec120_ivm5, integrationRec120_ivm6, integrationRec120_ivm7, integrationRec120_ivm8, integrationRec120_ivm9, integrationRec120_ivm10, integrationRec120_ivm11, integrationRec120_ivm12, integrationRec120_ivnat, integrationRec120_ivneg, recEnv] at h <;> norm_num at h

end

end OSR.Toolkit
