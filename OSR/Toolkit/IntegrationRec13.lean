module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem integrationRec13_iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem integrationRec13_iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem integrationRec13_iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem integrationRec13_iv3 : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem integrationRec13_iv4 : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem integrationRec13_ivm1 : intValue? (-1 : α) = some (-1) := by simpa using intValue?_intCast (α := α) (-1)

theorem integrationRec13_ivm2 : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem integrationRec13_ivm3 : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

theorem integrationRec13_ivnat (n : ℕ) [n.AtLeastTwo] : intValue? (OfNat.ofNat n : α) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n : ℤ)

theorem integrationRec13_ivneg (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(OfNat.ofNat n : α)) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n : ℤ))

theorem integrationRec13_ivm6 : intValue? (-6 : α) = some (-6) := by simpa using intValue?_intCast (α := α) (-6)

theorem integrationRec13_ivex2 : ∃ n, intValue? (2 : α) = some n ∧ 0 ≤ n := ⟨2, integrationRec13_iv2, by norm_num⟩

theorem integrationRec13_ivexInt (z : ℤ) : ∃ n, intValue? (z : α) = some n := ⟨z, intValue?_intCast z⟩

theorem integrationRec13_ivexm1 : ∃ n, intValue? (-1 : α) = some n := ⟨_, integrationRec13_ivm1⟩

theorem integrationRec13_ivm4 : intValue? (-4 : α) = some (-4) := by simpa using intValue?_intCast (α := α) (-4)

theorem integrationRec13_ivexm4 : ∃ n, intValue? (-4 : α) = some n := ⟨_, integrationRec13_ivm4⟩

theorem integrationRec13_ivexm6 : ∃ n, intValue? (-6 : α) = some n := ⟨_, integrationRec13_ivm6⟩

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem integrationRec13_rsin1 : Real.sin 1 ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'

theorem integrationRec13_csin1 : Complex.sin 1 ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact_mod_cast integrationRec13_rsin1

theorem rubi1212r39_counterexample_real : ¬ Rubi.S1_2_1_2.listRule39_superseded.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_2.listRule39_superseded.conditions Rubi.S1_2_1_2.listRule39_superseded.body Rubi.S1_2_1_2.listRule39_superseded.result Rubi.S1_2_1_2.listRule39_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [Rubi.S1_2_1_2.listRule39_superseded, Cond.Holds, Defined, eval, Interp.real, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg] <;> first | positivity | norm_num [integrationRec13_iv2, integrationRec13_ivm6, integrationRec13_ivex2, integrationRec13_ivexm6, integrationRec13_ivexm1, integrationRec13_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [Rubi.S1_2_1_2.listRule39_superseded, Defined, eval, Interp.real, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg, integrationRec13_ivm6, hw] <;> first | positivity | norm_num [integrationRec13_iv2, integrationRec13_ivm6, integrationRec13_ivex2, integrationRec13_ivexm6, integrationRec13_ivexm1, integrationRec13_ivexm4])
    (fun h w => w * (((Rubi.S1_2_1_2.listRule39_superseded.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_2_1_2.listRule39_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_2_1_2.listRule39_superseded, Defined, eval, Interp.real, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg, integrationRec13_ivm6, recEnv] at h <;> norm_num at h

theorem rubi1212r39_counterexample_complex : ¬ Rubi.S1_2_1_2.listRule39_superseded.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" Rubi.S1_2_1_2.listRule39_superseded.conditions Rubi.S1_2_1_2.listRule39_superseded.body Rubi.S1_2_1_2.listRule39_superseded.result Rubi.S1_2_1_2.listRule39_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [Rubi.S1_2_1_2.listRule39_superseded, Cond.Holds, Defined, eval, Interp.complex, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg] <;> first | positivity | norm_num [integrationRec13_iv2, integrationRec13_ivm6, integrationRec13_ivex2, integrationRec13_ivexm6, integrationRec13_ivexm1, integrationRec13_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [Rubi.S1_2_1_2.listRule39_superseded, Defined, eval, Interp.complex, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg, integrationRec13_ivm6, hw] <;> first | positivity | norm_num [integrationRec13_iv2, integrationRec13_ivm6, integrationRec13_ivex2, integrationRec13_ivexm6, integrationRec13_ivexm1, integrationRec13_ivexm4])
    (fun h w => w * (((Rubi.S1_2_1_2.listRule39_superseded.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_2_1_2.listRule39_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_2_1_2.listRule39_superseded, Defined, eval, Interp.complex, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg, integrationRec13_ivm6, recEnv] at h <;> norm_num at h

theorem rubi1212r40_counterexample_real : ¬ Rubi.S1_1_2_7.rule17_superseded.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" Rubi.S1_1_2_7.rule17_superseded.conditions Rubi.S1_1_2_7.rule17_superseded.body Rubi.S1_1_2_7.rule17_superseded.result Rubi.S1_1_2_7.rule17_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [Rubi.S1_1_2_7.rule17_superseded, Cond.Holds, Defined, eval, Interp.real, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg] <;> first | positivity | norm_num [integrationRec13_iv2, integrationRec13_ivm6, integrationRec13_ivex2, integrationRec13_ivexm6, integrationRec13_ivexm1, integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_2_7.rule17_superseded, Defined, eval, Interp.real, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg] <;> first | positivity | norm_num [integrationRec13_iv2, integrationRec13_ivm6, integrationRec13_ivex2, integrationRec13_ivexm6, integrationRec13_ivexm1, integrationRec13_ivexm4])
    (fun h w => w * (((Rubi.S1_1_2_7.rule17_superseded.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_2_7.rule17_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_2_7.rule17_superseded, Defined, eval, Interp.real, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg, integrationRec13_ivm6, recEnv] at h <;> norm_num at h

theorem rubi1212r40_counterexample_complex : ¬ Rubi.S1_1_2_7.rule17_superseded.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" Rubi.S1_1_2_7.rule17_superseded.conditions Rubi.S1_1_2_7.rule17_superseded.body Rubi.S1_1_2_7.rule17_superseded.result Rubi.S1_1_2_7.rule17_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [Rubi.S1_1_2_7.rule17_superseded, Cond.Holds, Defined, eval, Interp.complex, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg] <;> first | positivity | norm_num [integrationRec13_iv2, integrationRec13_ivm6, integrationRec13_ivex2, integrationRec13_ivexm6, integrationRec13_ivexm1, integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_2_7.rule17_superseded, Defined, eval, Interp.complex, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg] <;> first | positivity | norm_num [integrationRec13_iv2, integrationRec13_ivm6, integrationRec13_ivex2, integrationRec13_ivexm6, integrationRec13_ivexm1, integrationRec13_ivexm4])
    (fun h w => w * (((Rubi.S1_1_2_7.rule17_superseded.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_2_7.rule17_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_2_7.rule17_superseded, Defined, eval, Interp.complex, integrationRec13_iv0, integrationRec13_iv1, integrationRec13_iv2, integrationRec13_iv3, integrationRec13_iv4, integrationRec13_ivm1, integrationRec13_ivm2, integrationRec13_ivm3, integrationRec13_ivnat, integrationRec13_ivneg, integrationRec13_ivm6, recEnv] at h <;> norm_num at h

end

end OSR.Toolkit
