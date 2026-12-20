module

public import OSR.Rubi.Scaled
public import OSR.Handoff.Lp53RefR2
public import OSR.Handoff.Lp53RefR3
public import OSR.Handoff.Lp53RefR4
public import OSR.IntegrationRec192
public import OSR.Rubi.Stated.Section1_1_1_4
public import OSR.Rubi.Stated.Section1_1_2_8
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_2_1_2
public import OSR.Rubi.Stated.Section1_2_1_3List
public import OSR.Rubi.Stated.Section1_2_1_4List
public import OSR.Rubi.Stated.Section1_2_2_2
public import OSR.Rubi.Stated.Section1_2_2_3
public import OSR.Rubi.Stated.Section1_2_2_4
public import OSR.Rubi.Stated.Section1_2_2_7
public import OSR.Rubi.Stated.Section1_2_3_3
public import OSR.Rubi.Stated.Section1_2_3_4
public import OSR.Rubi.Stated.Section1_4_3
public import OSR.Rubi.Stated.Section2_3
public import OSR.Rubi.Stated.Section7_3_6

@[expose] public section

/-!
# Strengthened variants with nonzero conditions

Each rule here is a refuted or numerically false Rubi rule with conditions
`c ≠ 0` appended for the parameter expressions its result divides by or
raises to a negative power. The conditions are derived mechanically from the
result; each variant passed a numeric screen and is proved with
`OSR.Rubi.Scaled.antiderivRecHolds_scaled`: its result is a combination of
residual integrals whose integrands combine to the integrand.
Generated; do not edit by hand.
-/

namespace OSR.Rubi.Nonzero

open OSR OSR.Calculus OSR.Rubi.Scaled

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 400000

def release4173_1_1_1_4_r16 : CRule := { OSR.Lp53RefR2.r19 with
  id := "integration.release4173_1_1_1_4_r16_nondegenerate"
  conditions := OSR.Lp53RefR2.r19.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

theorem release4173_1_1_1_4_r16_real : release4173_1_1_1_4_r16.Holds .real := by
  show AntiderivRecHolds Interp.real release4173_1_1_1_4_r16.x release4173_1_1_1_4_r16.conditions release4173_1_1_1_4_r16.body release4173_1_1_1_4_r16.result release4173_1_1_1_4_r16.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem release4173_1_1_1_4_r16_complex : release4173_1_1_1_4_r16.Holds .complex := by
  show AntiderivRecHolds Interp.complex release4173_1_1_1_4_r16.x release4173_1_1_1_4_r16.conditions release4173_1_1_1_4_r16.body release4173_1_1_1_4_r16.result release4173_1_1_1_4_r16.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [release4173_1_1_1_4_r16, OSR.Lp53RefR2.r19, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def release4173_1_2_2_7_r7 : CRule := { OSR.Lp53RefR3.r96 with
  id := "integration.release4173_1_2_2_7_r7_nondegenerate"
  conditions := OSR.Lp53RefR3.r96.conditions ++ [.ne (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.int 0)] }

theorem release4173_1_2_2_7_r7_real : release4173_1_2_2_7_r7.Holds .real := by
  show AntiderivRecHolds Interp.real release4173_1_2_2_7_r7.x release4173_1_2_2_7_r7.conditions release4173_1_2_2_7_r7.body release4173_1_2_2_7_r7.result release4173_1_2_2_7_r7.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem release4173_1_2_2_7_r7_complex : release4173_1_2_2_7_r7.Holds .complex := by
  show AntiderivRecHolds Interp.complex release4173_1_2_2_7_r7.x release4173_1_2_2_7_r7.conditions release4173_1_2_2_7_r7.body release4173_1_2_2_7_r7.result release4173_1_2_2_7_r7.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [release4173_1_2_2_7_r7, OSR.Lp53RefR3.r96, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def release4173_1_2_2_7_r8 : CRule := { OSR.Lp53RefR3.r97 with
  id := "integration.release4173_1_2_2_7_r8_nondegenerate"
  conditions := OSR.Lp53RefR3.r97.conditions ++ [.ne (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.int 0)] }

theorem release4173_1_2_2_7_r8_real : release4173_1_2_2_7_r8.Holds .real := by
  show AntiderivRecHolds Interp.real release4173_1_2_2_7_r8.x release4173_1_2_2_7_r8.conditions release4173_1_2_2_7_r8.body release4173_1_2_2_7_r8.result release4173_1_2_2_7_r8.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem release4173_1_2_2_7_r8_complex : release4173_1_2_2_7_r8.Holds .complex := by
  show AntiderivRecHolds Interp.complex release4173_1_2_2_7_r8.x release4173_1_2_2_7_r8.conditions release4173_1_2_2_7_r8.body release4173_1_2_2_7_r8.result release4173_1_2_2_7_r8.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [release4173_1_2_2_7_r8, OSR.Lp53RefR3.r97, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_3_3_r31 : CRule := { OSR.IntegrationRec192.rubi133r31 with
  id := "integration.rubi_1_3_3_r31_nondegenerate"
  conditions := OSR.IntegrationRec192.rubi133r31.conditions ++ [.ne (.app2 .mul (.app2 .mul (.int (3)) (.var "c")) (.var "d")) (.int 0)] }

theorem rubi_1_3_3_r31_real : rubi_1_3_3_r31.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_3_3_r31.x rubi_1_3_3_r31.conditions rubi_1_3_3_r31.body rubi_1_3_3_r31.result rubi_1_3_3_r31.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.pow (.app2 .mul (.app2 .mul (.int (3)) (.var "c")) (.var "d")) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .mul (.app2 .mul (.int (3)) (.var "c")) (.var "d")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_3_3_r31_complex : rubi_1_3_3_r31.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_3_3_r31.x rubi_1_3_3_r31.conditions rubi_1_3_3_r31.body rubi_1_3_3_r31.result rubi_1_3_3_r31.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.pow (.app2 .mul (.app2 .mul (.int (3)) (.var "c")) (.var "d")) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .mul (.app2 .mul (.int (3)) (.var "c")) (.var "d")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_3_3_r31, OSR.IntegrationRec192.rubi133r31, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def release4173_5_3_6_r42 : CRule := { OSR.Lp53RefR4.r33 with
  id := "integration.release4173_5_3_6_r42_nondegenerate"
  conditions := OSR.Lp53RefR4.r33.conditions ++ [.ne (.var "c") (.int 0)] }

theorem release4173_5_3_6_r42_real : release4173_5_3_6_r42.Holds .real := by
  show AntiderivRecHolds Interp.real release4173_5_3_6_r42.x release4173_5_3_6_r42.conditions release4173_5_3_6_r42.body release4173_5_3_6_r42.result release4173_5_3_6_r42.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.int (1)) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_5_3_6_r42, OSR.Lp53RefR4.r33, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_5_3_6_r42, OSR.Lp53RefR4.r33, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [release4173_5_3_6_r42, OSR.Lp53RefR4.r33, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_5_3_6_r42, OSR.Lp53RefR4.r33, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_5_3_6_r42, OSR.Lp53RefR4.r33, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [release4173_5_3_6_r42, OSR.Lp53RefR4.r33, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def release4173_1_1_1_4_r17 : CRule := { OSR.Rubi.Section1_1_1_4.r1114c17 with
  id := "integration.release4173_1_1_1_4_r17_nondegenerate"
  conditions := OSR.Rubi.Section1_1_1_4.r1114c17.conditions ++ [.ne (.var "b") (.int 0)] }

theorem release4173_1_1_1_4_r17_complex : release4173_1_1_1_4_r17.Holds .complex := by
  show AntiderivRecHolds Interp.complex release4173_1_1_1_4_r17.x release4173_1_1_1_4_r17.conditions release4173_1_1_1_4_r17.body release4173_1_1_1_4_r17.result release4173_1_1_1_4_r17.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.var "h") (.pow (.var "b") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.var "b") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_1_1_4_r17, OSR.Rubi.Section1_1_1_4.r1114c17, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_1_1_4_r17, OSR.Rubi.Section1_1_1_4.r1114c17, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_1_1_4_r17, OSR.Rubi.Section1_1_1_4.r1114c17, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_1_1_4_r17, OSR.Rubi.Section1_1_1_4.r1114c17, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_1_1_4_r17, OSR.Rubi.Section1_1_1_4.r1114c17, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_1_1_4_r17, OSR.Rubi.Section1_1_1_4.r1114c17, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_1_2_8_r157 : CRule := { OSR.Rubi.Section1_1_2_8.rubi1128r157 with
  id := "integration.rubi_1_1_2_8_r157_nondegenerate"
  conditions := OSR.Rubi.Section1_1_2_8.rubi1128r157.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rubi_1_1_2_8_r157_real : rubi_1_1_2_8_r157.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_1_2_8_r157.x rubi_1_1_2_8_r157.conditions rubi_1_1_2_8_r157.body rubi_1_1_2_8_r157.result rubi_1_1_2_8_r157.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.var "e") (.var "d")) (.pow (.var "b") (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "b") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_1_2_8_r157_complex : rubi_1_1_2_8_r157.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_1_2_8_r157.x rubi_1_1_2_8_r157.conditions rubi_1_1_2_8_r157.body rubi_1_1_2_8_r157.result rubi_1_1_2_8_r157.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.var "e") (.var "d")) (.pow (.var "b") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "b") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r157, OSR.Rubi.Section1_1_2_8.rubi1128r157, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_1_2_8_r159 : CRule := { OSR.Rubi.Section1_1_2_8.rubi1128r159 with
  id := "integration.rubi_1_1_2_8_r159_nondegenerate"
  conditions := OSR.Rubi.Section1_1_2_8.rubi1128r159.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rubi_1_1_2_8_r159_real : rubi_1_1_2_8_r159.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_1_2_8_r159.x rubi_1_1_2_8_r159.conditions rubi_1_1_2_8_r159.body rubi_1_1_2_8_r159.result rubi_1_1_2_8_r159.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "b") (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "b") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_1_2_8_r159_complex : rubi_1_1_2_8_r159.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_1_2_8_r159.x rubi_1_1_2_8_r159.conditions rubi_1_1_2_8_r159.body rubi_1_1_2_8_r159.result rubi_1_1_2_8_r159.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "b") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "b") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r159, OSR.Rubi.Section1_1_2_8.rubi1128r159, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_1_2_8_r161 : CRule := { OSR.Rubi.Section1_1_2_8.rubi1128r161 with
  id := "integration.rubi_1_1_2_8_r161_nondegenerate"
  conditions := OSR.Rubi.Section1_1_2_8.rubi1128r161.conditions ++ [.ne (.var "a") (.int 0), .ne (.app2 .mul (.var "a") (.var "e")) (.int 0)] }

theorem rubi_1_1_2_8_r161_real : rubi_1_1_2_8_r161.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_1_2_8_r161.x rubi_1_1_2_8_r161.conditions rubi_1_1_2_8_r161.body rubi_1_1_2_8_r161.result rubi_1_1_2_8_r161.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "a") (.var "e")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_1_2_8_r161_complex : rubi_1_1_2_8_r161.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_1_2_8_r161.x rubi_1_1_2_8_r161.conditions rubi_1_1_2_8_r161.body rubi_1_1_2_8_r161.result rubi_1_1_2_8_r161.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "a") (.var "e")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r161, OSR.Rubi.Section1_1_2_8.rubi1128r161, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_1_2_8_r162 : CRule := { OSR.Rubi.Section1_1_2_8.rubi1128r162 with
  id := "integration.rubi_1_1_2_8_r162_nondegenerate"
  conditions := OSR.Rubi.Section1_1_2_8.rubi1128r162.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int 0)] }

theorem rubi_1_1_2_8_r162_complex : rubi_1_1_2_8_r162.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_1_2_8_r162.x rubi_1_1_2_8_r162.conditions rubi_1_1_2_8_r162.body rubi_1_1_2_8_r162.result rubi_1_1_2_8_r162.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "c")) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_8_r162, OSR.Rubi.Section1_1_2_8.rubi1128r162, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r162, OSR.Rubi.Section1_1_2_8.rubi1128r162, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r162, OSR.Rubi.Section1_1_2_8.rubi1128r162, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_8_r162, OSR.Rubi.Section1_1_2_8.rubi1128r162, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_8_r162, OSR.Rubi.Section1_1_2_8.rubi1128r162, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_8_r162, OSR.Rubi.Section1_1_2_8.rubi1128r162, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_1_2_9_r102 : CRule := { OSR.Rubi.Section1_1_2_9.rubi1129r102 with
  id := "integration.rubi_1_1_2_9_r102_nondegenerate"
  conditions := OSR.Rubi.Section1_1_2_9.rubi1129r102.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi_1_1_2_9_r102_real : rubi_1_1_2_9_r102.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_1_2_9_r102.x rubi_1_1_2_9_r102.conditions rubi_1_1_2_9_r102.body rubi_1_1_2_9_r102.result rubi_1_1_2_9_r102.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.var "g") (.pow (.var "c") (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_1_2_9_r102_complex : rubi_1_1_2_9_r102.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_1_2_9_r102.x rubi_1_1_2_9_r102.conditions rubi_1_1_2_9_r102.body rubi_1_1_2_9_r102.result rubi_1_1_2_9_r102.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.var "g") (.pow (.var "c") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_9_r102, OSR.Rubi.Section1_1_2_9.rubi1129r102, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_1_2_9_r103 : CRule := { OSR.Rubi.Section1_1_2_9.rubi1129r103 with
  id := "integration.rubi_1_1_2_9_r103_nondegenerate"
  conditions := OSR.Rubi.Section1_1_2_9.rubi1129r103.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi_1_1_2_9_r103_real : rubi_1_1_2_9_r103.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_1_2_9_r103.x rubi_1_1_2_9_r103.conditions rubi_1_1_2_9_r103.body rubi_1_1_2_9_r103.result rubi_1_1_2_9_r103.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.pow (.var "c") (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_9_r103, OSR.Rubi.Section1_1_2_9.rubi1129r103, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r103, OSR.Rubi.Section1_1_2_9.rubi1129r103, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_9_r103, OSR.Rubi.Section1_1_2_9.rubi1129r103, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_9_r103, OSR.Rubi.Section1_1_2_9.rubi1129r103, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r103, OSR.Rubi.Section1_1_2_9.rubi1129r103, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_9_r103, OSR.Rubi.Section1_1_2_9.rubi1129r103, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_1_2_9_r156 : CRule := { OSR.Rubi.Section1_1_2_9.rubi1129r156 with
  id := "integration.rubi_1_1_2_9_r156_nondegenerate"
  conditions := OSR.Rubi.Section1_1_2_9.rubi1129r156.conditions ++ [.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)] }

theorem rubi_1_1_2_9_r156_real : rubi_1_1_2_9_r156.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_1_2_9_r156.x rubi_1_1_2_9_r156.conditions rubi_1_1_2_9_r156.body rubi_1_1_2_9_r156.result rubi_1_1_2_9_r156.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_1_2_9_r156_complex : rubi_1_1_2_9_r156.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_1_2_9_r156.x rubi_1_1_2_9_r156.conditions rubi_1_1_2_9_r156.body rubi_1_1_2_9_r156.result rubi_1_1_2_9_r156.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_1_2_9_r156, OSR.Rubi.Section1_1_2_9.rubi1129r156, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_1_2_9_r174 : CRule := { OSR.Rubi.Section1_1_2_9.rubi1129r174 with
  id := "integration.rubi_1_1_2_9_r174_nondegenerate"
  conditions := OSR.Rubi.Section1_1_2_9.rubi1129r174.conditions ++ [.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)] }

theorem rubi_1_1_2_9_r174_real : rubi_1_1_2_9_r174.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_1_2_9_r174.x rubi_1_1_2_9_r174.conditions rubi_1_1_2_9_r174.body rubi_1_1_2_9_r174.result rubi_1_1_2_9_r174.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_1_2_9_r174_complex : rubi_1_1_2_9_r174.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_1_2_9_r174.x rubi_1_1_2_9_r174.conditions rubi_1_1_2_9_r174.body rubi_1_1_2_9_r174.result rubi_1_1_2_9_r174.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_1_2_9_r174, OSR.Rubi.Section1_1_2_9.rubi1129r174, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_2_r7 : CRule := { OSR.Rubi.Section1_2_1_2.rubi1212r7 with
  id := "integration.rubi_1_2_1_2_r7_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_2.rubi1212r7.conditions ++ [.ne (.app2 .mul (.int (2)) (.var "c")) (.int 0)] }

theorem rubi_1_2_1_2_r7_real : rubi_1_2_1_2_r7.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_1_2_r7.x rubi_1_2_1_2_r7.conditions rubi_1_2_1_2_r7.body rubi_1_2_1_2_r7.result rubi_1_2_1_2_r7.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.var "e") (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_2_r7, OSR.Rubi.Section1_2_1_2.rubi1212r7, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_2_r7, OSR.Rubi.Section1_2_1_2.rubi1212r7, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_2_1_2_r7, OSR.Rubi.Section1_2_1_2.rubi1212r7, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_2_r7, OSR.Rubi.Section1_2_1_2.rubi1212r7, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_2_r7, OSR.Rubi.Section1_2_1_2.rubi1212r7, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_2_1_2_r7, OSR.Rubi.Section1_2_1_2.rubi1212r7, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_2_r15 : CRule := { OSR.Rubi.Section1_2_1_2.rubi1212r15 with
  id := "integration.rubi_1_2_1_2_r15_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_2.rubi1212r15.conditions ++ [.ne (.var "e") (.int 0), .ne (.pow (.var "c") (.app2 .mul (.var "m") (.pow (.int (2)) (.int (-1))))) (.int 0), .ne (.var "c") (.int 0)] }

theorem rubi_1_2_1_2_r15_real : rubi_1_2_1_2_r15.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_1_2_r15.x rubi_1_2_1_2_r15.conditions rubi_1_2_1_2_r15.body rubi_1_2_1_2_r15.result rubi_1_2_1_2_r15.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.pow (.var "c") (.app2 .mul (.var "m") (.pow (.int (2)) (.int (-1))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_2_r15, OSR.Rubi.Section1_2_1_2.rubi1212r15, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_2_r15, OSR.Rubi.Section1_2_1_2.rubi1212r15, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_2_r15, OSR.Rubi.Section1_2_1_2.rubi1212r15, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_2_r15, OSR.Rubi.Section1_2_1_2.rubi1212r15, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_2_r15, OSR.Rubi.Section1_2_1_2.rubi1212r15, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_2_r15, OSR.Rubi.Section1_2_1_2.rubi1212r15, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_2_r16 : CRule := { OSR.Rubi.Section1_2_1_2.rubi1212r16 with
  id := "integration.rubi_1_2_1_2_r16_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_2.rubi1212r16.conditions ++ [.ne (.var "e") (.int 0), .ne (.pow (.var "c") (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.int (2)) (.int (-1))))) (.int 0), .ne (.var "c") (.int 0)] }

theorem rubi_1_2_1_2_r16_real : rubi_1_2_1_2_r16.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_1_2_r16.x rubi_1_2_1_2_r16.conditions rubi_1_2_1_2_r16.body rubi_1_2_1_2_r16.result rubi_1_2_1_2_r16.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.pow (.var "e") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.pow (.var "c") (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.int (2)) (.int (-1))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_2_1_2_r16_complex : rubi_1_2_1_2_r16.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_2_r16.x rubi_1_2_1_2_r16.conditions rubi_1_2_1_2_r16.body rubi_1_2_1_2_r16.result rubi_1_2_1_2_r16.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.pow (.var "e") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.pow (.var "c") (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.int (2)) (.int (-1))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_2_r16, OSR.Rubi.Section1_2_1_2.rubi1212r16, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_2_r48 : CRule := { OSR.Rubi.Section1_2_1_2.rubi1212r48 with
  id := "integration.rubi_1_2_1_2_r48_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_2.rubi1212r48.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

theorem rubi_1_2_1_2_r48_complex : rubi_1_2_1_2_r48.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_2_r48.x rubi_1_2_1_2_r48.conditions rubi_1_2_1_2_r48.body rubi_1_2_1_2_r48.result rubi_1_2_1_2_r48.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.int (1)) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_2_r48, OSR.Rubi.Section1_2_1_2.rubi1212r48, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_2_r48, OSR.Rubi.Section1_2_1_2.rubi1212r48, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_2_r48, OSR.Rubi.Section1_2_1_2.rubi1212r48, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_2_r48, OSR.Rubi.Section1_2_1_2.rubi1212r48, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_2_r48, OSR.Rubi.Section1_2_1_2.rubi1212r48, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_2_r48, OSR.Rubi.Section1_2_1_2.rubi1212r48, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_3_r23 : CRule := { OSR.Rubi.Section1_2_1_3List.rubi1213r23 with
  id := "integration.rubi_1_2_1_3_r23_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_3List.rubi1213r23.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

theorem rubi_1_2_1_3_r23_real : rubi_1_2_1_3_r23.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_1_3_r23.x rubi_1_2_1_3_r23.conditions rubi_1_2_1_3_r23.body rubi_1_2_1_3_r23.result rubi_1_2_1_3_r23.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.pow (.var "d") (.var "m")) (.pow (.var "e") (.var "m"))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_2_1_3_r23_complex : rubi_1_2_1_3_r23.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_3_r23.x rubi_1_2_1_3_r23.conditions rubi_1_2_1_3_r23.body rubi_1_2_1_3_r23.result rubi_1_2_1_3_r23.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.pow (.var "d") (.var "m")) (.pow (.var "e") (.var "m"))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_3_r23, OSR.Rubi.Section1_2_1_3List.rubi1213r23, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_old_r6 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r6Old with
  id := "integration.rubi_1_2_1_4_old_r6_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r6Old.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

theorem rubi_1_2_1_4_old_r6_real : rubi_1_2_1_4_old_r6.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_1_4_old_r6.x rubi_1_2_1_4_old_r6.conditions rubi_1_2_1_4_old_r6.body rubi_1_2_1_4_old_r6.result rubi_1_2_1_4_old_r6.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.int (1)) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_2_1_4_old_r6_complex : rubi_1_2_1_4_old_r6.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_4_old_r6.x rubi_1_2_1_4_old_r6.conditions rubi_1_2_1_4_old_r6.body rubi_1_2_1_4_old_r6.result rubi_1_2_1_4_old_r6.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.int (1)) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_old_r6, OSR.Rubi.Section1_2_1_4List.rubi1214r6Old, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_old_r7 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r7Old with
  id := "integration.rubi_1_2_1_4_old_r7_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r7Old.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

theorem rubi_1_2_1_4_old_r7_real : rubi_1_2_1_4_old_r7.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_1_4_old_r7.x rubi_1_2_1_4_old_r7.conditions rubi_1_2_1_4_old_r7.body rubi_1_2_1_4_old_r7.result rubi_1_2_1_4_old_r7.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.int (1)) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_old_r7, OSR.Rubi.Section1_2_1_4List.rubi1214r7Old, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_old_r7, OSR.Rubi.Section1_2_1_4List.rubi1214r7Old, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "p") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "p" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_1_4_old_r7, OSR.Rubi.Section1_2_1_4List.rubi1214r7Old, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_old_r7, OSR.Rubi.Section1_2_1_4List.rubi1214r7Old, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_old_r7, OSR.Rubi.Section1_2_1_4List.rubi1214r7Old, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "p") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "p" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_1_4_old_r7, OSR.Rubi.Section1_2_1_4List.rubi1214r7Old, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_r9 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r9 with
  id := "integration.rubi_1_2_1_4_r9_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r9.conditions ++ [.ne (.var "d") (.int 0), .ne (.pow (.var "a") (.var "m")) (.int 0), .ne (.var "a") (.int 0)] }

theorem rubi_1_2_1_4_r9_real : rubi_1_2_1_4_r9.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_1_4_r9.x rubi_1_2_1_4_r9.conditions rubi_1_2_1_4_r9.body rubi_1_2_1_4_r9.result rubi_1_2_1_4_r9.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.pow (.var "d") (.app2 .mul (.int (2)) (.var "m"))) (.pow (.pow (.var "a") (.var "m")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "p") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "p" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "p") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "p" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_2_1_4_r9_complex : rubi_1_2_1_4_r9.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_4_r9.x rubi_1_2_1_4_r9.conditions rubi_1_2_1_4_r9.body rubi_1_2_1_4_r9.result rubi_1_2_1_4_r9.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.pow (.var "d") (.app2 .mul (.int (2)) (.var "m"))) (.pow (.pow (.var "a") (.var "m")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "p") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "p" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "p") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "p" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_1_4_r9, OSR.Rubi.Section1_2_1_4List.rubi1214r9, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_r44 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r44 with
  id := "integration.rubi_1_2_1_4_r44_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r44.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

theorem rubi_1_2_1_4_r44_complex : rubi_1_2_1_4_r44.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_4_r44.x rubi_1_2_1_4_r44.conditions rubi_1_2_1_4_r44.body rubi_1_2_1_4_r44.result rubi_1_2_1_4_r44.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.int (1)) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r44, OSR.Rubi.Section1_2_1_4List.rubi1214r44, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r44, OSR.Rubi.Section1_2_1_4List.rubi1214r44, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "p") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "p" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_1_4_r44, OSR.Rubi.Section1_2_1_4List.rubi1214r44, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r44, OSR.Rubi.Section1_2_1_4List.rubi1214r44, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r44, OSR.Rubi.Section1_2_1_4List.rubi1214r44, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "p") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "p" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_1_4_r44, OSR.Rubi.Section1_2_1_4List.rubi1214r44, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_r49 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r49 with
  id := "integration.rubi_1_2_1_4_r49_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r49.conditions ++ [.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)] }

theorem rubi_1_2_1_4_r49_real : rubi_1_2_1_4_r49.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_1_4_r49.x rubi_1_2_1_4_r49.conditions rubi_1_2_1_4_r49.body rubi_1_2_1_4_r49.result rubi_1_2_1_4_r49.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r49, OSR.Rubi.Section1_2_1_4List.rubi1214r49, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r49, OSR.Rubi.Section1_2_1_4List.rubi1214r49, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_2_1_4_r49, OSR.Rubi.Section1_2_1_4List.rubi1214r49, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r49, OSR.Rubi.Section1_2_1_4List.rubi1214r49, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r49, OSR.Rubi.Section1_2_1_4List.rubi1214r49, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_2_1_4_r49, OSR.Rubi.Section1_2_1_4List.rubi1214r49, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_r50 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r50 with
  id := "integration.rubi_1_2_1_4_r50_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r50.conditions ++ [.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)] }

theorem rubi_1_2_1_4_r50_complex : rubi_1_2_1_4_r50.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_4_r50.x rubi_1_2_1_4_r50.conditions rubi_1_2_1_4_r50.body rubi_1_2_1_4_r50.result rubi_1_2_1_4_r50.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r50, OSR.Rubi.Section1_2_1_4List.rubi1214r50, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r50, OSR.Rubi.Section1_2_1_4List.rubi1214r50, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_2_1_4_r50, OSR.Rubi.Section1_2_1_4List.rubi1214r50, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r50, OSR.Rubi.Section1_2_1_4List.rubi1214r50, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r50, OSR.Rubi.Section1_2_1_4List.rubi1214r50, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_2_1_4_r50, OSR.Rubi.Section1_2_1_4List.rubi1214r50, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_r55 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r55 with
  id := "integration.rubi_1_2_1_4_r55_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r55.conditions ++ [.ne (.pow (.var "c") (.int (2))) (.int 0)] }

theorem rubi_1_2_1_4_r55_real : rubi_1_2_1_4_r55.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_1_4_r55.x rubi_1_2_1_4_r55.conditions rubi_1_2_1_4_r55.body rubi_1_2_1_4_r55.result rubi_1_2_1_4_r55.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.var "g") (.pow (.pow (.var "c") (.int (2))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.int (1)) (.pow (.pow (.var "c") (.int (2))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r55, OSR.Rubi.Section1_2_1_4List.rubi1214r55, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r55, OSR.Rubi.Section1_2_1_4List.rubi1214r55, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r55, OSR.Rubi.Section1_2_1_4List.rubi1214r55, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r55, OSR.Rubi.Section1_2_1_4List.rubi1214r55, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r55, OSR.Rubi.Section1_2_1_4List.rubi1214r55, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r55, OSR.Rubi.Section1_2_1_4List.rubi1214r55, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_r56 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r56 with
  id := "integration.rubi_1_2_1_4_r56_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r56.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi_1_2_1_4_r56_real : rubi_1_2_1_4_r56.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_1_4_r56.x rubi_1_2_1_4_r56.conditions rubi_1_2_1_4_r56.body rubi_1_2_1_4_r56.result rubi_1_2_1_4_r56.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.var "g") (.pow (.var "c") (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_2_1_4_r56_complex : rubi_1_2_1_4_r56.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_4_r56.x rubi_1_2_1_4_r56.conditions rubi_1_2_1_4_r56.body rubi_1_2_1_4_r56.result rubi_1_2_1_4_r56.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.var "g") (.pow (.var "c") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r56, OSR.Rubi.Section1_2_1_4List.rubi1214r56, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_r57 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r57 with
  id := "integration.rubi_1_2_1_4_r57_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r57.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi_1_2_1_4_r57_complex : rubi_1_2_1_4_r57.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_4_r57.x rubi_1_2_1_4_r57.conditions rubi_1_2_1_4_r57.body rubi_1_2_1_4_r57.result rubi_1_2_1_4_r57.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.pow (.var "c") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r57, OSR.Rubi.Section1_2_1_4List.rubi1214r57, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r57, OSR.Rubi.Section1_2_1_4List.rubi1214r57, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r57, OSR.Rubi.Section1_2_1_4List.rubi1214r57, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r57, OSR.Rubi.Section1_2_1_4List.rubi1214r57, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r57, OSR.Rubi.Section1_2_1_4List.rubi1214r57, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r57, OSR.Rubi.Section1_2_1_4List.rubi1214r57, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_r58 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r58 with
  id := "integration.rubi_1_2_1_4_r58_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r58.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi_1_2_1_4_r58_complex : rubi_1_2_1_4_r58.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_4_r58.x rubi_1_2_1_4_r58.conditions rubi_1_2_1_4_r58.body rubi_1_2_1_4_r58.result rubi_1_2_1_4_r58.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.pow (.var "c") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.int (1)) (.pow (.var "c") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r58, OSR.Rubi.Section1_2_1_4List.rubi1214r58, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r58, OSR.Rubi.Section1_2_1_4List.rubi1214r58, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r58, OSR.Rubi.Section1_2_1_4List.rubi1214r58, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r58, OSR.Rubi.Section1_2_1_4List.rubi1214r58, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r58, OSR.Rubi.Section1_2_1_4List.rubi1214r58, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r58, OSR.Rubi.Section1_2_1_4List.rubi1214r58, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_r59 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r59 with
  id := "integration.rubi_1_2_1_4_r59_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r59.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2))))) (.int 0)] }

theorem rubi_1_2_1_4_r59_complex : rubi_1_2_1_4_r59.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_4_r59.x rubi_1_2_1_4_r59.conditions rubi_1_2_1_4_r59.body rubi_1_2_1_4_r59.result rubi_1_2_1_4_r59.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2))))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.int (1)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r59, OSR.Rubi.Section1_2_1_4List.rubi1214r59, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r59, OSR.Rubi.Section1_2_1_4List.rubi1214r59, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r59, OSR.Rubi.Section1_2_1_4List.rubi1214r59, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r59, OSR.Rubi.Section1_2_1_4List.rubi1214r59, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r59, OSR.Rubi.Section1_2_1_4List.rubi1214r59, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r59, OSR.Rubi.Section1_2_1_4List.rubi1214r59, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_r98 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r98 with
  id := "integration.rubi_1_2_1_4_r98_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r98.conditions ++ [.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)] }

theorem rubi_1_2_1_4_r98_real : rubi_1_2_1_4_r98.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_1_4_r98.x rubi_1_2_1_4_r98.conditions rubi_1_2_1_4_r98.body rubi_1_2_1_4_r98.result rubi_1_2_1_4_r98.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r98, OSR.Rubi.Section1_2_1_4List.rubi1214r98, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r98, OSR.Rubi.Section1_2_1_4List.rubi1214r98, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r98, OSR.Rubi.Section1_2_1_4List.rubi1214r98, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r98, OSR.Rubi.Section1_2_1_4List.rubi1214r98, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r98, OSR.Rubi.Section1_2_1_4List.rubi1214r98, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r98, OSR.Rubi.Section1_2_1_4List.rubi1214r98, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_1_4_r99 : CRule := { OSR.Rubi.Section1_2_1_4List.rubi1214r99 with
  id := "integration.rubi_1_2_1_4_r99_nondegenerate"
  conditions := OSR.Rubi.Section1_2_1_4List.rubi1214r99.conditions ++ [.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)] }

theorem rubi_1_2_1_4_r99_complex : rubi_1_2_1_4_r99.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_1_4_r99.x rubi_1_2_1_4_r99.conditions rubi_1_2_1_4_r99.body rubi_1_2_1_4_r99.result rubi_1_2_1_4_r99.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_1_4_r99, OSR.Rubi.Section1_2_1_4List.rubi1214r99, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r99, OSR.Rubi.Section1_2_1_4List.rubi1214r99, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r99, OSR.Rubi.Section1_2_1_4List.rubi1214r99, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_1_4_r99, OSR.Rubi.Section1_2_1_4List.rubi1214r99, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_1_4_r99, OSR.Rubi.Section1_2_1_4List.rubi1214r99, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "p") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "p" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_1_4_r99, OSR.Rubi.Section1_2_1_4List.rubi1214r99, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_2_r33 : CRule := { OSR.Rubi.Section1_2_2_2.rubi1222r33 with
  id := "integration.rubi_1_2_2_2_r33_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_2.rubi1222r33.conditions ++ [.ne (.app2 .mul (.int (2)) (.var "c")) (.int 0)] }

theorem rubi_1_2_2_2_r33_real : rubi_1_2_2_2_r33.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_2_2_r33.x rubi_1_2_2_2_r33.conditions rubi_1_2_2_2_r33.body rubi_1_2_2_2_r33.result rubi_1_2_2_2_r33.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (2))))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.int (1)) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_2_2_2_r33_complex : rubi_1_2_2_2_r33.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_2_2_r33.x rubi_1_2_2_2_r33.conditions rubi_1_2_2_2_r33.body rubi_1_2_2_2_r33.result rubi_1_2_2_2_r33.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (2))))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.int (1)) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_2_2_2_r33, OSR.Rubi.Section1_2_2_2.rubi1222r33, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_2_r34 : CRule := { OSR.Rubi.Section1_2_2_2.rubi1222r34 with
  id := "integration.rubi_1_2_2_2_r34_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_2.rubi1222r34.conditions ++ [.ne (.app2 .mul (.int (2)) (.var "c")) (.int 0)] }

theorem rubi_1_2_2_2_r34_real : rubi_1_2_2_2_r34.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_2_2_r34.x rubi_1_2_2_2_r34.conditions rubi_1_2_2_2_r34.body rubi_1_2_2_2_r34.result rubi_1_2_2_2_r34.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (2)))))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.int (1)) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_2_r34, OSR.Rubi.Section1_2_2_2.rubi1222r34, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_2_r34, OSR.Rubi.Section1_2_2_2.rubi1222r34, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_2_2_2_r34, OSR.Rubi.Section1_2_2_2.rubi1222r34, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_2_r34, OSR.Rubi.Section1_2_2_2.rubi1222r34, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_2_r34, OSR.Rubi.Section1_2_2_2.rubi1222r34, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_2_2_2_r34, OSR.Rubi.Section1_2_2_2.rubi1222r34, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_3_r70 : CRule := { OSR.Rubi.Section1_2_2_3.rubi1223r70 with
  id := "integration.rubi_1_2_2_3_r70_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_3.rubi1223r70.conditions ++ [.ne (.app2 .mul (.int (2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int (2)))) (.int 0)] }

theorem rubi_1_2_2_3_r70_real : rubi_1_2_2_3_r70.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_2_3_r70.x rubi_1_2_2_3_r70.conditions rubi_1_2_2_3_r70.body rubi_1_2_2_3_r70.result rubi_1_2_2_3_r70.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int (2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int (2)))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int (2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int (2)))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "q") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "q" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "q") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "q" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_2_2_3_r70_complex : rubi_1_2_2_3_r70.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_2_3_r70.x rubi_1_2_2_3_r70.conditions rubi_1_2_2_3_r70.body rubi_1_2_2_3_r70.result rubi_1_2_2_3_r70.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int (2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int (2)))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int (2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int (2)))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "q") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "q" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "q") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "q" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_1_2_2_3_r70, OSR.Rubi.Section1_2_2_3.rubi1223r70, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_3_r82 : CRule := { OSR.Rubi.Section1_2_2_3.rubi1223r82 with
  id := "integration.rubi_1_2_2_3_r82_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_3.rubi1223r82.conditions ++ [.ne (.app2 .mul (.int (2)) (.var "c")) (.int 0)] }

theorem rubi_1_2_2_3_r82_complex : rubi_1_2_2_3_r82.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_2_3_r82.x rubi_1_2_2_3_r82.conditions rubi_1_2_2_3_r82.body rubi_1_2_2_3_r82.result rubi_1_2_2_3_r82.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (2)))))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.var "e") (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_3_r82, OSR.Rubi.Section1_2_2_3.rubi1223r82, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_3_r82, OSR.Rubi.Section1_2_2_3.rubi1223r82, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_2_2_3_r82, OSR.Rubi.Section1_2_2_3.rubi1223r82, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_3_r82, OSR.Rubi.Section1_2_2_3.rubi1223r82, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_3_r82, OSR.Rubi.Section1_2_2_3.rubi1223r82, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_2_2_3_r82, OSR.Rubi.Section1_2_2_3.rubi1223r82, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_3_r84 : CRule := { OSR.Rubi.Section1_2_2_3.rubi1223r84 with
  id := "integration.rubi_1_2_2_3_r84_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_3.rubi1223r84.conditions ++ [.ne (.app2 .mul (.int (2)) (.var "c")) (.int 0)] }

theorem rubi_1_2_2_3_r84_real : rubi_1_2_2_3_r84.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_2_3_r84.x rubi_1_2_2_3_r84.conditions rubi_1_2_2_3_r84.body rubi_1_2_2_3_r84.result rubi_1_2_2_3_r84.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (2))))))) (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.var "e") (.pow (.app2 .mul (.int (2)) (.var "c")) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_3_r84, OSR.Rubi.Section1_2_2_3.rubi1223r84, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_3_r84, OSR.Rubi.Section1_2_2_3.rubi1223r84, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_2_2_3_r84, OSR.Rubi.Section1_2_2_3.rubi1223r84, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_3_r84, OSR.Rubi.Section1_2_2_3.rubi1223r84, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_3_r84, OSR.Rubi.Section1_2_2_3.rubi1223r84, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_2_2_3_r84, OSR.Rubi.Section1_2_2_3.rubi1223r84, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def release4173_1_2_2_3_r81 : CRule := { OSR.Rubi.Section1_2_2_3.r1223c81 with
  id := "integration.release4173_1_2_2_3_r81_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_3.r1223c81.conditions ++ [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (2))))))) (.int 0)] }

theorem release4173_1_2_2_3_r81_real : release4173_1_2_2_3_r81.Holds .real := by
  show AntiderivRecHolds Interp.real release4173_1_2_2_3_r81.x release4173_1_2_2_3_r81.conditions release4173_1_2_2_3_r81.body release4173_1_2_2_3_r81.result release4173_1_2_2_3_r81.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (2))))))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (2))))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem release4173_1_2_2_3_r81_complex : release4173_1_2_2_3_r81.Holds .complex := by
  show AntiderivRecHolds Interp.complex release4173_1_2_2_3_r81.x release4173_1_2_2_3_r81.conditions release4173_1_2_2_3_r81.body release4173_1_2_2_3_r81.result release4173_1_2_2_3_r81.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (2))))))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (2))))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [release4173_1_2_2_3_r81, OSR.Rubi.Section1_2_2_3.r1223c81, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def release4173_1_2_2_4_r48 : CRule := { OSR.Rubi.Section1_2_2_4.r1224c48 with
  id := "integration.release4173_1_2_2_4_r48_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_4.r1224c48.conditions ++ [.ne (.var "c") (.int 0)] }

theorem release4173_1_2_2_4_r48_real : release4173_1_2_2_4_r48.Holds .real := by
  show AntiderivRecHolds Interp.real release4173_1_2_2_4_r48.x release4173_1_2_2_4_r48.conditions release4173_1_2_2_4_r48.body release4173_1_2_2_4_r48.result release4173_1_2_2_4_r48.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "f") (.int (2)))) (.pow (.var "c") (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (2)))) (.pow (.var "c") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem release4173_1_2_2_4_r48_complex : release4173_1_2_2_4_r48.Holds .complex := by
  show AntiderivRecHolds Interp.complex release4173_1_2_2_4_r48.x release4173_1_2_2_4_r48.conditions release4173_1_2_2_4_r48.body release4173_1_2_2_4_r48.result release4173_1_2_2_4_r48.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "f") (.int (2)))) (.pow (.var "c") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (2)))) (.pow (.var "c") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_2_2_4_r48, OSR.Rubi.Section1_2_2_4.r1224c48, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def release4173_1_2_2_4_r49 : CRule := { OSR.Rubi.Section1_2_2_4.r1224c49 with
  id := "integration.release4173_1_2_2_4_r49_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_4.r1224c49.conditions ++ [.ne (.var "a") (.int 0), .ne (.app2 .mul (.var "a") (.pow (.var "f") (.int (2)))) (.int 0)] }

theorem release4173_1_2_2_4_r49_real : release4173_1_2_2_4_r49.Holds .real := by
  show AntiderivRecHolds Interp.real release4173_1_2_2_4_r49.x release4173_1_2_2_4_r49.conditions release4173_1_2_2_4_r49.body release4173_1_2_2_4_r49.result release4173_1_2_2_4_r49.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.var "d") (.pow (.var "a") (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.app2 .mul (.var "a") (.pow (.var "f") (.int (2)))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.r1224c49, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.r1224c49, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.r1224c49, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.r1224c49, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.r1224c49, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.r1224c49, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def release4173_1_2_2_4_r50 : CRule := { OSR.Rubi.Section1_2_2_4.r1224c50 with
  id := "integration.release4173_1_2_2_4_r50_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_4.r1224c50.conditions ++ [.ne (.var "a") (.int 0), .ne (.app2 .mul (.var "a") (.pow (.var "f") (.int (2)))) (.int 0)] }

theorem release4173_1_2_2_4_r50_complex : release4173_1_2_2_4_r50.Holds .complex := by
  show AntiderivRecHolds Interp.complex release4173_1_2_2_4_r50.x release4173_1_2_2_4_r50.conditions release4173_1_2_2_4_r50.body release4173_1_2_2_4_r50.result release4173_1_2_2_4_r50.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.var "d") (.pow (.var "a") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "a") (.pow (.var "f") (.int (2)))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.r1224c50, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.r1224c50, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.r1224c50, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.r1224c50, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.r1224c50, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.r1224c50, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def release4173_1_2_2_4_r53 : CRule := { OSR.Rubi.Section1_2_2_4.r1224c53 with
  id := "integration.release4173_1_2_2_4_r53_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_4.r1224c53.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int 0)] }

theorem release4173_1_2_2_4_r53_real : release4173_1_2_2_4_r53.Holds .real := by
  show AntiderivRecHolds Interp.real release4173_1_2_2_4_r53.x release4173_1_2_2_4_r53.conditions release4173_1_2_2_4_r53.body release4173_1_2_2_4_r53.result release4173_1_2_2_4_r53.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.pow (.var "f") (.int (2)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.pow (.var "f") (.int (2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_4_r53, OSR.Rubi.Section1_2_2_4.r1224c53, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_4_r53, OSR.Rubi.Section1_2_2_4.r1224c53, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_2_2_4_r53, OSR.Rubi.Section1_2_2_4.r1224c53, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_4_r53, OSR.Rubi.Section1_2_2_4.r1224c53, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_4_r53, OSR.Rubi.Section1_2_2_4.r1224c53, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [release4173_1_2_2_4_r53, OSR.Rubi.Section1_2_2_4.r1224c53, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_4_r49 : CRule := { OSR.Rubi.Section1_2_2_4.rubi1224r49 with
  id := "integration.rubi_1_2_2_4_r49_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_4.rubi1224r49.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int 0)] }

theorem rubi_1_2_2_4_r49_complex : rubi_1_2_2_4_r49.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_2_4_r49.x rubi_1_2_2_4_r49.conditions rubi_1_2_2_4_r49.body rubi_1_2_2_4_r49.result rubi_1_2_2_4_r49.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.pow (.var "e") (.int (2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.int (1)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.rubi1224r49, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.rubi1224r49, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.rubi1224r49, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.rubi1224r49, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.rubi1224r49, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_2_4_r49, OSR.Rubi.Section1_2_2_4.rubi1224r49, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_4_r50 : CRule := { OSR.Rubi.Section1_2_2_4.rubi1224r50 with
  id := "integration.rubi_1_2_2_4_r50_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_4.rubi1224r50.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int 0)] }

theorem rubi_1_2_2_4_r50_real : rubi_1_2_2_4_r50.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_2_4_r50.x rubi_1_2_2_4_r50.conditions rubi_1_2_2_4_r50.body rubi_1_2_2_4_r50.result rubi_1_2_2_4_r50.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.pow (.var "e") (.int (2))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.var "c") (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.rubi1224r50, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.rubi1224r50, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.rubi1224r50, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.rubi1224r50, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.rubi1224r50, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_2_4_r50, OSR.Rubi.Section1_2_2_4.rubi1224r50, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_4_r41 : CRule := { OSR.Rubi.Section1_2_2_4.rubi1224r41 with
  id := "integration.rubi_1_2_2_4_r41_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_4.rubi1224r41.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi_1_2_2_4_r41_complex : rubi_1_2_2_4_r41.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_2_4_r41.x rubi_1_2_2_4_r41.conditions rubi_1_2_2_4_r41.body rubi_1_2_2_4_r41.result rubi_1_2_2_4_r41.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "f") (.int (2)))) (.pow (.var "c") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (2)))) (.pow (.var "c") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_4_r41, OSR.Rubi.Section1_2_2_4.rubi1224r41, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_4_r41, OSR.Rubi.Section1_2_2_4.rubi1224r41, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_2_4_r41, OSR.Rubi.Section1_2_2_4.rubi1224r41, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_4_r41, OSR.Rubi.Section1_2_2_4.rubi1224r41, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_4_r41, OSR.Rubi.Section1_2_2_4.rubi1224r41, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_2_4_r41, OSR.Rubi.Section1_2_2_4.rubi1224r41, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_4_r42 : CRule := { OSR.Rubi.Section1_2_2_4.rubi1224r42 with
  id := "integration.rubi_1_2_2_4_r42_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_4.rubi1224r42.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi_1_2_2_4_r42_real : rubi_1_2_2_4_r42.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_2_4_r42.x rubi_1_2_2_4_r42.conditions rubi_1_2_2_4_r42.body rubi_1_2_2_4_r42.result rubi_1_2_2_4_r42.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "f") (.int (2)))) (.pow (.var "c") (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (2)))) (.pow (.var "c") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_4_r42, OSR.Rubi.Section1_2_2_4.rubi1224r42, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_4_r42, OSR.Rubi.Section1_2_2_4.rubi1224r42, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_2_4_r42, OSR.Rubi.Section1_2_2_4.rubi1224r42, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_4_r42, OSR.Rubi.Section1_2_2_4.rubi1224r42, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_4_r42, OSR.Rubi.Section1_2_2_4.rubi1224r42, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_2_4_r42, OSR.Rubi.Section1_2_2_4.rubi1224r42, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_4_r43 : CRule := { OSR.Rubi.Section1_2_2_4.rubi1224r43 with
  id := "integration.rubi_1_2_2_4_r43_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_4.rubi1224r43.conditions ++ [.ne (.var "a") (.int 0), .ne (.app2 .mul (.var "a") (.pow (.var "f") (.int (2)))) (.int 0)] }

theorem rubi_1_2_2_4_r43_complex : rubi_1_2_2_4_r43.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_2_4_r43.x rubi_1_2_2_4_r43.conditions rubi_1_2_2_4_r43.body rubi_1_2_2_4_r43.result rubi_1_2_2_4_r43.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.var "d") (.pow (.var "a") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.app2 .mul (.var "a") (.pow (.var "f") (.int (2)))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_4_r43, OSR.Rubi.Section1_2_2_4.rubi1224r43, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_4_r43, OSR.Rubi.Section1_2_2_4.rubi1224r43, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_2_4_r43, OSR.Rubi.Section1_2_2_4.rubi1224r43, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_4_r43, OSR.Rubi.Section1_2_2_4.rubi1224r43, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_4_r43, OSR.Rubi.Section1_2_2_4.rubi1224r43, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "q") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "q" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_1_2_2_4_r43, OSR.Rubi.Section1_2_2_4.rubi1224r43, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def release4173_1_2_2_7_r22 : CRule := { OSR.Rubi.Section1_2_2_7.r1227c22 with
  id := "integration.release4173_1_2_2_7_r22_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_7.r1227c22.conditions ++ [.ne (.var "e") (.int 0)] }

theorem release4173_1_2_2_7_r22_complex : release4173_1_2_2_7_r22.Holds .complex := by
  show AntiderivRecHolds Interp.complex release4173_1_2_2_7_r22.x release4173_1_2_2_7_r22.conditions release4173_1_2_2_7_r22.body release4173_1_2_2_7_r22.result release4173_1_2_2_7_r22.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.var "B") (.pow (.var "e") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "B"))) (.pow (.var "e") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [release4173_1_2_2_7_r22, OSR.Rubi.Section1_2_2_7.r1227c22, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_7_r22, OSR.Rubi.Section1_2_2_7.r1227c22, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [release4173_1_2_2_7_r22, OSR.Rubi.Section1_2_2_7.r1227c22, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [release4173_1_2_2_7_r22, OSR.Rubi.Section1_2_2_7.r1227c22, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [release4173_1_2_2_7_r22, OSR.Rubi.Section1_2_2_7.r1227c22, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [release4173_1_2_2_7_r22, OSR.Rubi.Section1_2_2_7.r1227c22, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_7_r15 : CRule := { OSR.Rubi.Section1_2_2_7.rubi1227r15 with
  id := "integration.rubi_1_2_2_7_r15_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_7.rubi1227r15.conditions ++ [.ne (.var "e") (.int 0)] }

theorem rubi_1_2_2_7_r15_complex : rubi_1_2_2_7_r15.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_2_7_r15.x rubi_1_2_2_7_r15.conditions rubi_1_2_2_7_r15.body rubi_1_2_2_7_r15.result rubi_1_2_2_7_r15.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.var "B") (.pow (.var "e") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "B"))) (.pow (.var "e") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_7_r15, OSR.Rubi.Section1_2_2_7.rubi1227r15, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_7_r15, OSR.Rubi.Section1_2_2_7.rubi1227r15, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_2_2_7_r15, OSR.Rubi.Section1_2_2_7.rubi1227r15, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_7_r15, OSR.Rubi.Section1_2_2_7.rubi1227r15, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_7_r15, OSR.Rubi.Section1_2_2_7.rubi1227r15, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_2_2_7_r15, OSR.Rubi.Section1_2_2_7.rubi1227r15, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_2_7_r16 : CRule := { OSR.Rubi.Section1_2_2_7.rubi1227r16 with
  id := "integration.rubi_1_2_2_7_r16_nondegenerate"
  conditions := OSR.Rubi.Section1_2_2_7.rubi1227r16.conditions ++ [.ne (.var "e") (.int 0)] }

theorem rubi_1_2_2_7_r16_real : rubi_1_2_2_7_r16.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_2_7_r16.x rubi_1_2_2_7_r16.conditions rubi_1_2_2_7_r16.body rubi_1_2_2_7_r16.result rubi_1_2_2_7_r16.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.var "B") (.pow (.var "e") (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "B"))) (.pow (.var "e") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_2_2_7_r16_complex : rubi_1_2_2_7_r16.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_2_7_r16.x rubi_1_2_2_7_r16.conditions rubi_1_2_2_7_r16.body rubi_1_2_2_7_r16.result rubi_1_2_2_7_r16.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.var "B") (.pow (.var "e") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "B"))) (.pow (.var "e") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_2_2_7_r16, OSR.Rubi.Section1_2_2_7.rubi1227r16, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_3_3_r71 : CRule := { OSR.Rubi.Section1_2_3_3.rubi1233r71 with
  id := "integration.rubi_1_2_3_3_r71_nondegenerate"
  conditions := OSR.Rubi.Section1_2_3_3.rubi1233r71.conditions ++ [.ne (.app2 .mul (.int (2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int (2)))) (.int 0)] }

theorem rubi_1_2_3_3_r71_real : rubi_1_2_3_3_r71.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_3_3_r71.x rubi_1_2_3_3_r71.conditions rubi_1_2_3_3_r71.body rubi_1_2_3_3_r71.result rubi_1_2_3_3_r71.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int (2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int (2)))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int (2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int (2)))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n2") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n2" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "q") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "q" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n2") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n2" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "q") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "q" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_2_3_3_r71_complex : rubi_1_2_3_3_r71.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_3_3_r71.x rubi_1_2_3_3_r71.conditions rubi_1_2_3_3_r71.body rubi_1_2_3_3_r71.result rubi_1_2_3_3_r71.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int (2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int (2)))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int (2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int (2)))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n2") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n2" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "q") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "q" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n2") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n2" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "q") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "q" = (k2 : _) := (intValue?_eq _ _).1 hk2
    simp [rubi_1_2_3_3_r71, OSR.Rubi.Section1_2_3_3.rubi1233r71, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_3_4_r45 : CRule := { OSR.Rubi.Section1_2_3_4.rubi1234r45 with
  id := "integration.rubi_1_2_3_4_r45_nondegenerate"
  conditions := OSR.Rubi.Section1_2_3_4.rubi1234r45.conditions ++ [.ne (.var "f") (.int 0), .ne (.pow (.var "c") (.int (2))) (.int 0)] }

theorem rubi_1_2_3_4_r45_complex : rubi_1_2_3_4_r45.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_3_4_r45.x rubi_1_2_3_4_r45.conditions rubi_1_2_3_4_r45.body rubi_1_2_3_4_r45.result rubi_1_2_3_4_r45.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.pow (.var "f") (.app2 .mul (.int (2)) (.var "n"))) (.pow (.pow (.var "c") (.int (2))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.app2 .mul (.int (2)) (.var "n")))) (.pow (.pow (.var "c") (.int (2))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_3_4_r45, OSR.Rubi.Section1_2_3_4.rubi1234r45, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_3_4_r45, OSR.Rubi.Section1_2_3_4.rubi1234r45, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "n2") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "n2" = (k2 : _) := (intValue?_eq _ _).1 hk2
    rcases hk3 : intValue? (env "q") with _ | k3
    · simp_all [Defined, eval]
    have he3 : env "q" = (k3 : _) := (intValue?_eq _ _).1 hk3
    simp [rubi_1_2_3_4_r45, OSR.Rubi.Section1_2_3_4.rubi1234r45, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, hk3, he3, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2, he3] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_3_4_r45, OSR.Rubi.Section1_2_3_4.rubi1234r45, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_3_4_r45, OSR.Rubi.Section1_2_3_4.rubi1234r45, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "n2") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "n2" = (k2 : _) := (intValue?_eq _ _).1 hk2
    rcases hk3 : intValue? (env "q") with _ | k3
    · simp_all [Defined, eval]
    have he3 : env "q" = (k3 : _) := (intValue?_eq _ _).1 hk3
    simp [rubi_1_2_3_4_r45, OSR.Rubi.Section1_2_3_4.rubi1234r45, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, hk3, he3, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2, he3] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_2_3_4_r55 : CRule := { OSR.Rubi.Section1_2_3_4.rubi1234r55 with
  id := "integration.rubi_1_2_3_4_r55_nondegenerate"
  conditions := OSR.Rubi.Section1_2_3_4.rubi1234r55.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int 0)] }

theorem rubi_1_2_3_4_r55_real : rubi_1_2_3_4_r55.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_2_3_4_r55.x rubi_1_2_3_4_r55.conditions rubi_1_2_3_4_r55.body rubi_1_2_3_4_r55.result rubi_1_2_3_4_r55.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.pow (.var "e") (.int (2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.int (1)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "n2") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "n2" = (k2 : _) := (intValue?_eq _ _).1 hk2
    rcases hk3 : intValue? (env "q") with _ | k3
    · simp_all [Defined, eval]
    have he3 : env "q" = (k3 : _) := (intValue?_eq _ _).1 hk3
    simp [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, hk3, he3, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2, he3] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "n2") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "n2" = (k2 : _) := (intValue?_eq _ _).1 hk2
    rcases hk3 : intValue? (env "q") with _ | k3
    · simp_all [Defined, eval]
    have he3 : env "q" = (k3 : _) := (intValue?_eq _ _).1 hk3
    simp [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, hk3, he3, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2, he3] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_2_3_4_r55_complex : rubi_1_2_3_4_r55.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_2_3_4_r55.x rubi_1_2_3_4_r55.conditions rubi_1_2_3_4_r55.body rubi_1_2_3_4_r55.result rubi_1_2_3_4_r55.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.pow (.var "e") (.int (2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.int (1)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "n2") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "n2" = (k2 : _) := (intValue?_eq _ _).1 hk2
    rcases hk3 : intValue? (env "q") with _ | k3
    · simp_all [Defined, eval]
    have he3 : env "q" = (k3 : _) := (intValue?_eq _ _).1 hk3
    simp [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, hk3, he3, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2, he3] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "m") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "m" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "n") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "n" = (k1 : _) := (intValue?_eq _ _).1 hk1
    rcases hk2 : intValue? (env "n2") with _ | k2
    · simp_all [Defined, eval]
    have he2 : env "n2" = (k2 : _) := (intValue?_eq _ _).1 hk2
    rcases hk3 : intValue? (env "q") with _ | k3
    · simp_all [Defined, eval]
    have he3 : env "q" = (k3 : _) := (intValue?_eq _ _).1 hk3
    simp [rubi_1_2_3_4_r55, OSR.Rubi.Section1_2_3_4.rubi1234r55, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, hk2, he2, hk3, he3, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1, he2, he3] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_3_3_r32 : CRule := { OSR.Rubi.Section1_4_3.rubi133r32 with
  id := "integration.rubi_1_3_3_r32_nondegenerate"
  conditions := OSR.Rubi.Section1_4_3.rubi133r32.conditions ++ [.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (28))) (.var "a")) (.pow (.var "d") (.int (3)))))) (.int 0)] }

theorem rubi_1_3_3_r32_real : rubi_1_3_3_r32.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_1_3_3_r32.x rubi_1_3_3_r32.conditions rubi_1_3_3_r32.body rubi_1_3_3_r32.result rubi_1_3_3_r32.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (6)) (.var "a")) (.pow (.var "d") (.int (4)))) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (22))) (.var "a")) (.pow (.var "d") (.int (3)))))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (28))) (.var "a")) (.pow (.var "d") (.int (3)))))) (.int (-1)))) else if h = "I2" then eval Interp.real env (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (28))) (.var "a")) (.pow (.var "d") (.int (3)))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

theorem rubi_1_3_3_r32_complex : rubi_1_3_3_r32.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_3_3_r32.x rubi_1_3_3_r32.conditions rubi_1_3_3_r32.body rubi_1_3_3_r32.result rubi_1_3_3_r32.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (6)) (.var "a")) (.pow (.var "d") (.int (4)))) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (22))) (.var "a")) (.pow (.var "d") (.int (3)))))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (28))) (.var "a")) (.pow (.var "d") (.int (3)))))) (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (28))) (.var "a")) (.pow (.var "d") (.int (3)))))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_3_3_r32, OSR.Rubi.Section1_4_3.rubi133r32, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_1_3_3_r40 : CRule := { OSR.Rubi.Section1_4_3.rubi133r40 with
  id := "integration.rubi_1_3_3_r40_nondegenerate"
  conditions := OSR.Rubi.Section1_4_3.rubi133r40.conditions ++ [.ne (.var "d") (.int 0)] }

theorem rubi_1_3_3_r40_complex : rubi_1_3_3_r40.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_1_3_3_r40.x rubi_1_3_3_r40.conditions rubi_1_3_3_r40.body rubi_1_3_3_r40.result rubi_1_3_3_r40.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))) else if h = "I2" then eval Interp.complex env (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_1_3_3_r40, OSR.Rubi.Section1_4_3.rubi133r40, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_3_3_r40, OSR.Rubi.Section1_4_3.rubi133r40, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    skip
    simp [rubi_1_3_3_r40, OSR.Rubi.Section1_4_3.rubi133r40, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_1_3_3_r40, OSR.Rubi.Section1_4_3.rubi133r40, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_1_3_3_r40, OSR.Rubi.Section1_4_3.rubi133r40, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    skip
    simp [rubi_1_3_3_r40, OSR.Rubi.Section1_4_3.rubi133r40, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [id] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_2_3_r81 : CRule := { OSR.Rubi.Section2_3.rubi23r81 with
  id := "integration.rubi_2_3_r81_nondegenerate"
  conditions := OSR.Rubi.Section2_3.rubi23r81.conditions ++ [.ne (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.int 0), .ne (.var "F") (.int 0), .ne (.pow (.var "F") (.app2 .mul (.var "n") (.var "v"))) (.int 0)] }

theorem rubi_2_3_r81_real : rubi_2_3_r81.Holds .real := by
  show AntiderivRecHolds Interp.real rubi_2_3_r81.x rubi_2_3_r81.conditions rubi_2_3_r81.body rubi_2_3_r81.result rubi_2_3_r81.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.real env (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.var "n")) (.pow (.pow (.var "F") (.app2 .mul (.var "n") (.var "v"))) (.int (-1)))) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_2_3_r81, OSR.Rubi.Section2_3.rubi23r81, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_2_3_r81, OSR.Rubi.Section2_3.rubi23r81, Defined, eval, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "v") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "v" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_2_3_r81, OSR.Rubi.Section2_3.rubi23r81, Defined, eval, recEnv, Function.update_apply, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_2_3_r81, OSR.Rubi.Section2_3.rubi23r81, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_2_3_r81, OSR.Rubi.Section2_3.rubi23r81, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "n") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "n" = (k0 : _) := (intValue?_eq _ _).1 hk0
    rcases hk1 : intValue? (env "v") with _ | k1
    · simp_all [Defined, eval]
    have he1 : env "v" = (k1 : _) := (intValue?_eq _ _).1 hk1
    simp [rubi_2_3_r81, OSR.Rubi.Section2_3.rubi23r81, Defined, eval, Interp.real, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, hk1, he1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0, he1] at *; field_simp; ring_nf; done)
      | (fail "no closer")

def rubi_7_3_3_r36 : CRule := { OSR.Rubi.Section7_3_6.rubi733r36 with
  id := "integration.rubi_7_3_3_r36_nondegenerate"
  conditions := OSR.Rubi.Section7_3_6.rubi733r36.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi_7_3_3_r36_complex : rubi_7_3_3_r36.Holds .complex := by
  show AntiderivRecHolds Interp.complex rubi_7_3_3_r36.x rubi_7_3_3_r36.conditions rubi_7_3_3_r36.body rubi_7_3_3_r36.result rubi_7_3_3_r36.integrals
  refine antiderivRecHolds_scaled _ (fun env h => if h = "I1" then eval Interp.complex env (.pow (.var "c") (.var "p")) else 0) ?_ ?_
  · intro env hc w₀ hF₀ Φ w
    simp only [rubi_7_3_3_r36, OSR.Rubi.Section7_3_6.rubi733r36, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_7_3_3_r36, OSR.Rubi.Section7_3_6.rubi733r36, Defined, eval, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hF₀
    try casesm* _ ∧ _
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_7_3_3_r36, OSR.Rubi.Section7_3_6.rubi733r36, Defined, eval, recEnv, Function.update_apply, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")
  · intro env hc w hw
    simp only [rubi_7_3_3_r36, OSR.Rubi.Section7_3_6.rubi733r36, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true, Cond.Holds] at hc
    try simp [Cond.Holds, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast] at hc
    try simp [rubi_7_3_3_r36, OSR.Rubi.Section7_3_6.rubi733r36, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw
    rcases hk0 : intValue? (env "p") with _ | k0
    · simp_all [Defined, eval]
    have he0 : env "p" = (k0 : _) := (intValue?_eq _ _).1 hk0
    simp [rubi_7_3_3_r36, OSR.Rubi.Section7_3_6.rubi733r36, Defined, eval, Interp.complex, iv_zero, iv_one, iv_neg_one, iv_ofNat, iv_neg_ofNat, iv_cast_add, iv_cast_sub, iv_cast_mul, iv_ofNat_mul_cast, iv_cast_add_one, iv_cast_sub_one, intValue?_intCast, hk0, he0, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at hw ⊢
    try casesm* _ ∧ _
    and_intros
    all_goals first
      | assumption
      | (field_simp; done)
      | (field_simp; ring_nf; done)
      | (intro hz; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (simp_all; done)
      | (intro hz; ring_nf at *; field_simp at hz; first | exact absurd hz ‹_› | (simp_all; done))
      | (ring_nf; done)
      | (ring_nf at *; field_simp; ring_nf; done)
      | (ring_nf at *; field_simp; ring; done)
      | (simp only [he0] at *; field_simp; ring_nf; done)
      | (fail "no closer")

/-- The variants, as catalogue entries. -/
def entries : List CEntry := [
  { rule := release4173_1_1_1_4_r16, ruleDecl := ``release4173_1_1_1_4_r16,
    proofs := [(.real, ``release4173_1_1_1_4_r16_real), (.complex, ``release4173_1_1_1_4_r16_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[b c + (-1 a) d, 0] is appended to the conditions of integration.release4173_1_1_1_4_r16, which stays refuted; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := release4173_1_2_2_7_r7, ruleDecl := ``release4173_1_2_2_7_r7,
    proofs := [(.real, ``release4173_1_2_2_7_r7_real), (.complex, ``release4173_1_2_2_7_r7_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[(2 d) e, 0] is appended to the conditions of integration.release4173_1_2_2_7_r7, which stays refuted; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := release4173_1_2_2_7_r8, ruleDecl := ``release4173_1_2_2_7_r8,
    proofs := [(.real, ``release4173_1_2_2_7_r8_real), (.complex, ``release4173_1_2_2_7_r8_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[(2 d) e, 0] is appended to the conditions of integration.release4173_1_2_2_7_r8, which stays refuted; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_3_3_r31, ruleDecl := ``rubi_1_3_3_r31,
    proofs := [(.real, ``rubi_1_3_3_r31_real), (.complex, ``rubi_1_3_3_r31_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[(3 c) d, 0] is appended to the conditions of integration.rubi_1_3_3_r31, which stays refuted; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := release4173_5_3_6_r42, ruleDecl := ``release4173_5_3_6_r42,
    proofs := [(.real, ``release4173_5_3_6_r42_real)], unproved := [.complex],
    findings := ["strengthened: the condition NeQ[c, 0] is appended to the conditions of integration.release4173_5_3_6_r42, which stays refuted; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := release4173_1_1_1_4_r17, ruleDecl := ``release4173_1_1_1_4_r17,
    proofs := [(.complex, ``release4173_1_1_1_4_r17_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[b, 0] is appended to the conditions of the mechanically stated rule integration.release4173_1_1_1_4_r17, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_1_2_8_r157, ruleDecl := ``rubi_1_1_2_8_r157,
    proofs := [(.real, ``rubi_1_1_2_8_r157_real), (.complex, ``rubi_1_1_2_8_r157_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[b, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_1_2_8_r157, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_1_2_8_r159, ruleDecl := ``rubi_1_1_2_8_r159,
    proofs := [(.real, ``rubi_1_1_2_8_r159_real), (.complex, ``rubi_1_1_2_8_r159_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[b, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_1_2_8_r159, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_1_2_8_r161, ruleDecl := ``rubi_1_1_2_8_r161,
    proofs := [(.real, ``rubi_1_1_2_8_r161_real), (.complex, ``rubi_1_1_2_8_r161_complex)], unproved := [],
    findings := ["strengthened: the conditions NeQ[a, 0], NeQ[a e, 0] are appended to the conditions of the mechanically stated rule integration.rubi_1_1_2_8_r161, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_1_2_8_r162, ruleDecl := ``rubi_1_1_2_8_r162,
    proofs := [(.complex, ``rubi_1_1_2_8_r162_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[b c^2 + a d^2, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_1_2_8_r162, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_1_2_9_r102, ruleDecl := ``rubi_1_1_2_9_r102,
    proofs := [(.real, ``rubi_1_1_2_9_r102_real), (.complex, ``rubi_1_1_2_9_r102_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_1_2_9_r102, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_1_2_9_r103, ruleDecl := ``rubi_1_1_2_9_r103,
    proofs := [(.real, ``rubi_1_1_2_9_r103_real)], unproved := [.complex],
    findings := ["strengthened: the condition NeQ[c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_1_2_9_r103, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_1_2_9_r156, ruleDecl := ``rubi_1_1_2_9_r156,
    proofs := [(.real, ``rubi_1_1_2_9_r156_real), (.complex, ``rubi_1_1_2_9_r156_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[e (e f + (-1 d) g), 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_1_2_9_r156, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_1_2_9_r174, ruleDecl := ``rubi_1_1_2_9_r174,
    proofs := [(.real, ``rubi_1_1_2_9_r174_real), (.complex, ``rubi_1_1_2_9_r174_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[e (e f + (-1 d) g), 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_1_2_9_r174, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_2_r7, ruleDecl := ``rubi_1_2_1_2_r7,
    proofs := [(.real, ``rubi_1_2_1_2_r7_real)], unproved := [.complex],
    findings := ["strengthened: the condition NeQ[2 c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_2_r7, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_2_r15, ruleDecl := ``rubi_1_2_1_2_r15,
    proofs := [(.real, ``rubi_1_2_1_2_r15_real)], unproved := [.complex],
    findings := ["strengthened: the conditions NeQ[e, 0], NeQ[c^(m 2^-1), 0], NeQ[c, 0] are appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_2_r15, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_2_r16, ruleDecl := ``rubi_1_2_1_2_r16,
    proofs := [(.real, ``rubi_1_2_1_2_r16_real), (.complex, ``rubi_1_2_1_2_r16_complex)], unproved := [],
    findings := ["strengthened: the conditions NeQ[e, 0], NeQ[c^((m + -1 1) 2^-1), 0], NeQ[c, 0] are appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_2_r16, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_2_r48, ruleDecl := ``rubi_1_2_1_2_r48,
    proofs := [(.complex, ``rubi_1_2_1_2_r48_complex)], unproved := [.real],
    findings := ["strengthened: the conditions NeQ[d, 0], NeQ[e, 0] are appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_2_r48, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_3_r23, ruleDecl := ``rubi_1_2_1_3_r23,
    proofs := [(.real, ``rubi_1_2_1_3_r23_real), (.complex, ``rubi_1_2_1_3_r23_complex)], unproved := [],
    findings := ["strengthened: the conditions NeQ[d, 0], NeQ[e, 0] are appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_3_r23, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_old_r6, ruleDecl := ``rubi_1_2_1_4_old_r6,
    proofs := [(.real, ``rubi_1_2_1_4_old_r6_real), (.complex, ``rubi_1_2_1_4_old_r6_complex)], unproved := [],
    findings := ["strengthened: the conditions NeQ[d, 0], NeQ[e, 0] are appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_old_r6, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_old_r7, ruleDecl := ``rubi_1_2_1_4_old_r7,
    proofs := [(.real, ``rubi_1_2_1_4_old_r7_real)], unproved := [.complex],
    findings := ["strengthened: the conditions NeQ[d, 0], NeQ[e, 0] are appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_old_r7, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_r9, ruleDecl := ``rubi_1_2_1_4_r9,
    proofs := [(.real, ``rubi_1_2_1_4_r9_real), (.complex, ``rubi_1_2_1_4_r9_complex)], unproved := [],
    findings := ["strengthened: the conditions NeQ[d, 0], NeQ[a^m, 0], NeQ[a, 0] are appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_r9, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_r44, ruleDecl := ``rubi_1_2_1_4_r44,
    proofs := [(.complex, ``rubi_1_2_1_4_r44_complex)], unproved := [.real],
    findings := ["strengthened: the conditions NeQ[d, 0], NeQ[e, 0] are appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_r44, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_r49, ruleDecl := ``rubi_1_2_1_4_r49,
    proofs := [(.real, ``rubi_1_2_1_4_r49_real)], unproved := [.complex],
    findings := ["strengthened: the condition NeQ[e (e f + (-1 d) g), 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_r49, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_r50, ruleDecl := ``rubi_1_2_1_4_r50,
    proofs := [(.complex, ``rubi_1_2_1_4_r50_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[e (e f + (-1 d) g), 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_r50, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_r55, ruleDecl := ``rubi_1_2_1_4_r55,
    proofs := [(.real, ``rubi_1_2_1_4_r55_real)], unproved := [.complex],
    findings := ["strengthened: the condition NeQ[c^2, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_r55, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_r56, ruleDecl := ``rubi_1_2_1_4_r56,
    proofs := [(.real, ``rubi_1_2_1_4_r56_real), (.complex, ``rubi_1_2_1_4_r56_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_r56, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_r57, ruleDecl := ``rubi_1_2_1_4_r57,
    proofs := [(.complex, ``rubi_1_2_1_4_r57_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_r57, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_r58, ruleDecl := ``rubi_1_2_1_4_r58,
    proofs := [(.complex, ``rubi_1_2_1_4_r58_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_r58, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_r59, ruleDecl := ``rubi_1_2_1_4_r59,
    proofs := [(.complex, ``rubi_1_2_1_4_r59_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[c f^2 + ((-1 b) f) g + a g^2, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_r59, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_r98, ruleDecl := ``rubi_1_2_1_4_r98,
    proofs := [(.real, ``rubi_1_2_1_4_r98_real)], unproved := [.complex],
    findings := ["strengthened: the condition NeQ[e (e f + (-1 d) g), 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_r98, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_1_4_r99, ruleDecl := ``rubi_1_2_1_4_r99,
    proofs := [(.complex, ``rubi_1_2_1_4_r99_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[e (e f + (-1 d) g), 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_1_4_r99, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_2_r33, ruleDecl := ``rubi_1_2_2_2_r33,
    proofs := [(.real, ``rubi_1_2_2_2_r33_real), (.complex, ``rubi_1_2_2_2_r33_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[2 c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_2_r33, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_2_r34, ruleDecl := ``rubi_1_2_2_2_r34,
    proofs := [(.real, ``rubi_1_2_2_2_r34_real)], unproved := [.complex],
    findings := ["strengthened: the condition NeQ[2 c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_2_r34, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_3_r70, ruleDecl := ``rubi_1_2_2_3_r70,
    proofs := [(.real, ``rubi_1_2_2_3_r70_real), (.complex, ``rubi_1_2_2_3_r70_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[2 root((-1 a) c, 2), 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_3_r70, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_3_r82, ruleDecl := ``rubi_1_2_2_3_r82,
    proofs := [(.complex, ``rubi_1_2_2_3_r82_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[2 c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_3_r82, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_3_r84, ruleDecl := ``rubi_1_2_2_3_r84,
    proofs := [(.real, ``rubi_1_2_2_3_r84_real)], unproved := [.complex],
    findings := ["strengthened: the condition NeQ[2 c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_3_r84, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := release4173_1_2_2_3_r81, ruleDecl := ``release4173_1_2_2_3_r81,
    proofs := [(.real, ``release4173_1_2_2_3_r81_real), (.complex, ``release4173_1_2_2_3_r81_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[(2 c) d + (-1 e) (b + -1 root(b^2 + ((-1 4) a) c, 2)), 0] is appended to the conditions of the mechanically stated rule integration.release4173_1_2_2_3_r81, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := release4173_1_2_2_4_r48, ruleDecl := ``release4173_1_2_2_4_r48,
    proofs := [(.real, ``release4173_1_2_2_4_r48_real), (.complex, ``release4173_1_2_2_4_r48_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[c, 0] is appended to the conditions of the mechanically stated rule integration.release4173_1_2_2_4_r48, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := release4173_1_2_2_4_r49, ruleDecl := ``release4173_1_2_2_4_r49,
    proofs := [(.real, ``release4173_1_2_2_4_r49_real)], unproved := [.complex],
    findings := ["strengthened: the conditions NeQ[a, 0], NeQ[a f^2, 0] are appended to the conditions of the mechanically stated rule integration.release4173_1_2_2_4_r49, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := release4173_1_2_2_4_r50, ruleDecl := ``release4173_1_2_2_4_r50,
    proofs := [(.complex, ``release4173_1_2_2_4_r50_complex)], unproved := [.real],
    findings := ["strengthened: the conditions NeQ[a, 0], NeQ[a f^2, 0] are appended to the conditions of the mechanically stated rule integration.release4173_1_2_2_4_r50, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := release4173_1_2_2_4_r53, ruleDecl := ``release4173_1_2_2_4_r53,
    proofs := [(.real, ``release4173_1_2_2_4_r53_real)], unproved := [.complex],
    findings := ["strengthened: the condition NeQ[c d^2 + ((-1 b) d) e + a e^2, 0] is appended to the conditions of the mechanically stated rule integration.release4173_1_2_2_4_r53, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_4_r49, ruleDecl := ``rubi_1_2_2_4_r49,
    proofs := [(.complex, ``rubi_1_2_2_4_r49_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[c d^2 + ((-1 b) d) e + a e^2, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_4_r49, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_4_r50, ruleDecl := ``rubi_1_2_2_4_r50,
    proofs := [(.real, ``rubi_1_2_2_4_r50_real)], unproved := [.complex],
    findings := ["strengthened: the condition NeQ[c d^2 + a e^2, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_4_r50, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_4_r41, ruleDecl := ``rubi_1_2_2_4_r41,
    proofs := [(.complex, ``rubi_1_2_2_4_r41_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_4_r41, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_4_r42, ruleDecl := ``rubi_1_2_2_4_r42,
    proofs := [(.real, ``rubi_1_2_2_4_r42_real)], unproved := [.complex],
    findings := ["strengthened: the condition NeQ[c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_4_r42, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_4_r43, ruleDecl := ``rubi_1_2_2_4_r43,
    proofs := [(.complex, ``rubi_1_2_2_4_r43_complex)], unproved := [.real],
    findings := ["strengthened: the conditions NeQ[a, 0], NeQ[a f^2, 0] are appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_4_r43, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := release4173_1_2_2_7_r22, ruleDecl := ``release4173_1_2_2_7_r22,
    proofs := [(.complex, ``release4173_1_2_2_7_r22_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[e, 0] is appended to the conditions of the mechanically stated rule integration.release4173_1_2_2_7_r22, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_7_r15, ruleDecl := ``rubi_1_2_2_7_r15,
    proofs := [(.complex, ``rubi_1_2_2_7_r15_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[e, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_7_r15, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_2_7_r16, ruleDecl := ``rubi_1_2_2_7_r16,
    proofs := [(.real, ``rubi_1_2_2_7_r16_real), (.complex, ``rubi_1_2_2_7_r16_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[e, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_2_7_r16, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_3_3_r71, ruleDecl := ``rubi_1_2_3_3_r71,
    proofs := [(.real, ``rubi_1_2_3_3_r71_real), (.complex, ``rubi_1_2_3_3_r71_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[2 root((-1 a) c, 2), 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_3_3_r71, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_3_4_r45, ruleDecl := ``rubi_1_2_3_4_r45,
    proofs := [(.complex, ``rubi_1_2_3_4_r45_complex)], unproved := [.real],
    findings := ["strengthened: the conditions NeQ[f, 0], NeQ[c^2, 0] are appended to the conditions of the mechanically stated rule integration.rubi_1_2_3_4_r45, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_2_3_4_r55, ruleDecl := ``rubi_1_2_3_4_r55,
    proofs := [(.real, ``rubi_1_2_3_4_r55_real), (.complex, ``rubi_1_2_3_4_r55_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[c d^2 + ((-1 b) d) e + a e^2, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_2_3_4_r55, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_3_3_r32, ruleDecl := ``rubi_1_3_3_r32,
    proofs := [(.real, ``rubi_1_3_3_r32_real), (.complex, ``rubi_1_3_3_r32_complex)], unproved := [],
    findings := ["strengthened: the condition NeQ[(c d) (b c^3 + ((-1 28) a) d^3), 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_3_3_r32, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_1_3_3_r40, ruleDecl := ``rubi_1_3_3_r40,
    proofs := [(.complex, ``rubi_1_3_3_r40_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[d, 0] is appended to the conditions of the mechanically stated rule integration.rubi_1_3_3_r40, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_2_3_r81, ruleDecl := ``rubi_2_3_r81,
    proofs := [(.real, ``rubi_2_3_r81_real)], unproved := [.complex],
    findings := ["strengthened: the conditions NeQ[a F^v, 0], NeQ[F, 0], NeQ[F^(n v), 0] are appended to the conditions of the mechanically stated rule integration.rubi_2_3_r81, which the numeric screen found false; they exclude the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] },
  { rule := rubi_7_3_3_r36, ruleDecl := ``rubi_7_3_3_r36,
    proofs := [(.complex, ``rubi_7_3_3_r36_complex)], unproved := [.real],
    findings := ["strengthened: the condition NeQ[c, 0] is appended to the conditions of the mechanically stated rule integration.rubi_7_3_3_r36, which the numeric screen found false; it excludes the zero values of the parameter expressions the result divides by or raises to a negative power. Derived mechanically and proved by OSR.Rubi.Scaled: the integrand is the same combination of the residual integrands."] }
]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.Rubi.Nonzero
