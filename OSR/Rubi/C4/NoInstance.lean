module

public import OSR.Toolkit.NoInstance
public import OSR.Rubi.C4.S4_1_1_1.Stated2
public import OSR.Rubi.C4.S4_1_2_1.Stated2
public import OSR.Rubi.C4.S4_1_2_1.StatedLocallyConstantFactor
public import OSR.Rubi.C4.S4_1_5.Proofs1
public import OSR.Rubi.C4.S4_1_5.Stated
public import OSR.Rubi.C4.S4_1_5.Stated3
public import OSR.Rubi.C4.S4_1_5.Stated4
public import OSR.Rubi.C4.S4_1_6.Stated
public import OSR.Rubi.C4.S4_1_6.Stated3
public import OSR.Rubi.C4.S4_1_6.Stated4
public import OSR.Rubi.C4.S4_3_10.Proofs1
public import OSR.Rubi.C4.S4_3_10.Stated
public import OSR.Rubi.C4.S4_3_10.Stated2
public import OSR.Rubi.C4.S4_3_1_1.Proofs
public import OSR.Rubi.C4.S4_3_1_1.Stated
public import OSR.Rubi.C4.S4_3_1_2.Proofs4
public import OSR.Rubi.C4.S4_3_1_2.Stated
public import OSR.Rubi.C4.S4_3_1_2.Stated2
public import OSR.Rubi.C4.S4_3_1_2.Stated3
public import OSR.Rubi.C4.S4_3_2_1.Proofs1
public import OSR.Rubi.C4.S4_3_2_1.Proofs2
public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Rubi.C4.S4_3_3_1.Proofs1
public import OSR.Rubi.C4.S4_3_3_1.Stated
public import OSR.Rubi.C4.S4_3_4_1.Stated
public import OSR.Rubi.C4.S4_3_4_2.Stated
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_7_5.Stated
public import OSR.Rubi.C4.S4_7_7.Proofs1
public import OSR.Rubi.C4.S4_7_7.Stated
public import OSR.Rubi.C4.S4_7_8.Stated
public import OSR.Rubi.C4.S4_7_9.Proofs4
public import OSR.Rubi.C4.S4_7_9.Stated
public import OSR.Toolkit.NoInstanceVariant

@[expose] public section

/-! # Chapter 4: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi.S4_1_1_1

theorem rule22_no_real_instance : rule22.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hi := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  simp only [rule22, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have hp : ∀ k : ℤ, ¬ env "n" = k := fun k h => hi (2*k) (by rw [h]; push_cast; ring)
  have k : 0 < env "a" + env "b"*Real.sin (env "c" + env "d"*t) := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have a0 : env "a" ≤ 0 := h2.elim le_of_lt fun h => by linarith
  have : (env "b"*Real.sin (env "c" + env "d"*t))^2 ≤ (env "a")^2 := by
    have e : (env "a")^2 = (env "b")^2 := by linarith
    rw [e, mul_pow]
    nlinarith [Real.sin_sq_le_one (env "c" + env "d"*t), mul_nonneg (sq_nonneg (env "b")) (sub_nonneg.2 (Real.sin_sq_le_one (env "c" + env "d"*t)))]
  nlinarith

end OSR.Rubi.S4_1_1_1

namespace OSR.Rubi.S4_1_2_1

theorem rule54_no_real_instance : rule54.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  simp only [rule54, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "a" + env "b"*Real.sin (env "e" + env "f"*t) := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have a0 : env "a" ≤ 0 := h2.elim le_of_lt fun h => by linarith
  have : (env "b"*Real.sin (env "e" + env "f"*t))^2 ≤ (env "a")^2 := by
    have e : (env "a")^2 = (env "b")^2 := by linarith
    rw [e, mul_pow]
    nlinarith [Real.sin_sq_le_one (env "e" + env "f"*t), mul_nonneg (sq_nonneg (env "b")) (sub_nonneg.2 (Real.sin_sq_le_one (env "e" + env "f"*t)))]
  nlinarith

end OSR.Rubi.S4_1_2_1

namespace OSR.Rubi.S4_1_5

theorem rule1_no_real_instance : rule1.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rule1_nondegenerate_no_real_instance : rule1_nondegenerate.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_right "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rule9_no_real_instance : rule9.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule10_no_real_instance : rule10.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule11_no_real_instance : rule11.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule12_no_real_instance : rule12.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule21_no_real_instance : rule21.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule22_no_real_instance : rule22.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule40_no_real_instance : rule40.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rule8_no_real_instance : rule8.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  rcases h1 with h | h
  · nlinarith [sq_nonneg (env "a"), sq_nonneg (env "b")]
  · exact h2 (by linarith)

theorem rule13_no_real_instance : rule13.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule14_no_real_instance : rule14.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

end OSR.Rubi.S4_1_5

namespace OSR.Rubi.S4_1_6

theorem rule6_no_real_instance : rule6.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rule16_no_real_instance : rule16.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rule8_no_real_instance : rule8.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h0 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h0
  simp [intValue?_eq, Interp.real, Interp.withExt] at h0
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  simp only [rule8, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 ≤ env "a" + env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t) := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have r0 := Real.sqrt_nonneg (env "b"^2 + env "c"^2)
  have r2 := Real.sq_sqrt (show 0 ≤ env "b"^2 + env "c"^2 by positivity)
  have le : env "a" + √(env "b"^2 + env "c"^2) ≤ 0 := by
    rcases h1.2 with h | h <;> linarith
  have cs : (env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t))^2 ≤ env "b"^2 + env "c"^2 := by
    nlinarith [sq_nonneg (env "b"*Real.sin (env "d" + env "e"*t) - env "c"*Real.cos (env "d" + env "e"*t)), Real.sin_sq_add_cos_sq (env "d" + env "e"*t)]
  have up : env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t) ≤ √(env "b"^2 + env "c"^2) := Real.le_sqrt_of_sq_le cs
  have eq : env "a" = -√(env "b"^2 + env "c"^2) := by linarith
  exact h0 (by rw [eq]; linarith [r2, neg_sq (√(env "b"^2 + env "c"^2))])

theorem rule18_no_real_instance : rule18.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h0 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h0
  simp [intValue?_eq, Interp.real, Interp.withExt] at h0
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  simp only [rule18, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 ≤ env "a" + env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t) := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have r0 := Real.sqrt_nonneg (env "b"^2 + env "c"^2)
  have r2 := Real.sq_sqrt (show 0 ≤ env "b"^2 + env "c"^2 by positivity)
  have le : env "a" + √(env "b"^2 + env "c"^2) ≤ 0 := by
    rcases h1.2 with h | h <;> linarith
  have cs : (env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t))^2 ≤ env "b"^2 + env "c"^2 := by
    nlinarith [sq_nonneg (env "b"*Real.sin (env "d" + env "e"*t) - env "c"*Real.cos (env "d" + env "e"*t)), Real.sin_sq_add_cos_sq (env "d" + env "e"*t)]
  have up : env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t) ≤ √(env "b"^2 + env "c"^2) := Real.le_sqrt_of_sq_le cs
  have eq : env "a" = -√(env "b"^2 + env "c"^2) := by linarith
  exact h0 (by rw [eq]; linarith [r2, neg_sq (√(env "b"^2 + env "c"^2))])

theorem rule21_no_real_instance : rule21.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rule22_no_real_instance : rule22.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule23_no_real_instance : rule23.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

end OSR.Rubi.S4_1_6

namespace OSR.Rubi.S4_3_1_1

theorem rule8_no_real_instance : rule8.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rule8_nondegenerate_no_real_instance : rule8_nondegenerate.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule9_no_real_instance : rule9.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rule10_no_real_instance : rule10.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rule11_no_real_instance : rule11.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

end OSR.Rubi.S4_3_1_1

namespace OSR.Rubi.S4_3_1_2

theorem rule2_no_real_instance : rule2.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rule3_no_real_instance : rule3.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule4_source_no_real_instance : rule4_source.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := sumSq_iff.1 (hc (sumSq "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule4_source, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  simp [intValue?_eq, Interp.real, Interp.withExt, h1, h2] at hv

theorem rule5_no_real_instance : rule5.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rule6_no_real_instance : rule6.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rule8_no_real_instance : rule8.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule9_no_real_instance : rule9.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 7) rfl)

theorem rule10_no_real_instance : rule10.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule12_no_real_instance : rule12.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 7) rfl)

theorem rule13_no_real_instance : rule13.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 8) rfl)

theorem rule14_no_real_instance : rule14.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule16_no_real_instance : rule16.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 9) rfl)

theorem rule17_no_real_instance : rule17.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 8) rfl)

theorem rule18_no_real_instance : rule18.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 7) rfl)

theorem rule19_no_real_instance : rule19.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 7) rfl)

theorem rule22_no_real_instance : rule22.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rule32_no_real_instance : rule32.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rule33_no_real_instance : rule33.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule7_no_real_instance : rule7.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rule11_no_real_instance : rule11.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rule15_no_real_instance : rule15.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 30) rfl)

theorem rule15_nondegenerate_no_real_instance : rule15_nondegenerate.NoRealInstance [] :=
  rule15_no_real_instance.append rfl rfl (List.subset_append_left _ _)

end OSR.Rubi.S4_3_1_2

namespace OSR.Rubi.S4_3_2_1

theorem rule2_no_real_instance : rule2.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rule5_no_real_instance : rule5.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule5_nondegenerate_no_real_instance : rule5_nondegenerate.NoRealInstance [] :=
  rule5_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule6_no_real_instance : rule6.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule6_nondegenerate_no_real_instance : rule6_nondegenerate.NoRealInstance [] :=
  rule6_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule13_source_no_real_instance : rule13_source.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "c" "d" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rule18_no_real_instance : rule18.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "c" "d" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rule21_no_real_instance : rule21.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule21_nondegenerate_no_real_instance : rule21_nondegenerate.NoRealInstance [] :=
  rule21_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule25_source_no_real_instance : rule25_source.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule26_no_real_instance : rule26.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule26_nondegenerate_no_real_instance : rule26_nondegenerate.NoRealInstance [] :=
  rule26_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule27_no_real_instance : rule27.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule27_nondegenerate_no_real_instance : rule27_nondegenerate.NoRealInstance [] :=
  rule27_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule28_no_real_instance : rule28.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule28_nondegenerate_no_real_instance : rule28_nondegenerate.NoRealInstance [] :=
  rule28_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule29_no_real_instance : rule29.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule29_nondegenerate_no_real_instance : rule29_nondegenerate.NoRealInstance [] :=
  rule29_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule30_no_real_instance : rule30.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule30_nondegenerate_no_real_instance : rule30_nondegenerate.NoRealInstance [] :=
  rule30_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule31_no_real_instance : rule31.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule31_nondegenerate_no_real_instance : rule31_nondegenerate.NoRealInstance [] :=
  rule31_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule32_no_real_instance : rule32.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule33_no_real_instance : rule33.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule33_nondegenerate_no_real_instance : rule33_nondegenerate.NoRealInstance [] :=
  rule33_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule34_no_real_instance : rule34.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule34_nondegenerate_no_real_instance : rule34_nondegenerate.NoRealInstance [] :=
  rule34_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule35_no_real_instance : rule35.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule36_no_real_instance : rule36.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule37_no_real_instance : rule37.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule37_nondegenerate_no_real_instance : rule37_nondegenerate.NoRealInstance [] :=
  rule37_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule38_no_real_instance : rule38.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule39_no_real_instance : rule39.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule39_nondegenerate_no_real_instance : rule39_nondegenerate.NoRealInstance [] :=
  rule39_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule40_no_real_instance : rule40.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule40_nondegenerate_no_real_instance : rule40_nondegenerate.NoRealInstance [] :=
  rule40_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule41_no_real_instance : rule41.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule41_nondegenerate_no_real_instance : rule41_nondegenerate.NoRealInstance [] :=
  rule41_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule42_no_real_instance : rule42.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule42_nondegenerate_no_real_instance : rule42_nondegenerate.NoRealInstance [] :=
  rule42_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule43_no_real_instance : rule43.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule44_source_no_real_instance : rule44_source.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule45_no_real_instance : rule45.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

end OSR.Rubi.S4_3_2_1

namespace OSR.Rubi.S4_3_3_1

theorem rule1_no_real_instance : rule1.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rule3_no_real_instance : rule3.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule6_no_real_instance : rule6.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rule6_nondegenerate_no_real_instance : rule6_nondegenerate.NoRealInstance [] :=
  rule6_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule7_no_real_instance : rule7.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rule8_no_real_instance : rule8.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rule9_no_real_instance : rule9.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rule10_no_real_instance : rule10.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule10_nondegenerate_no_real_instance : rule10_nondegenerate.NoRealInstance [] :=
  rule10_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule11_no_real_instance : rule11.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule11_nondegenerate_no_real_instance : rule11_nondegenerate.NoRealInstance [] :=
  rule11_no_real_instance.append rfl rfl (List.subset_append_left _ _)

theorem rule12_no_real_instance : rule12.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule13_no_real_instance : rule13.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule13_nondegenerate_no_real_instance : rule13_nondegenerate.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule15_no_real_instance : rule15.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule16_no_real_instance : rule16.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "A" "B" (List.mem_of_getElem? (i := 5) rfl)
    (List.mem_of_getElem? (i := 9) rfl)

theorem rule31_no_real_instance : rule31.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_right "A" "B" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 8) rfl)

end OSR.Rubi.S4_3_3_1

namespace OSR.Rubi.S4_3_4_1

theorem rule5_no_real_instance : rule5.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_right "a" "b" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule6_no_real_instance : rule6.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_right "a" "b" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

end OSR.Rubi.S4_3_4_1

namespace OSR.Rubi.S4_3_4_2

theorem rule8_no_real_instance : rule8.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule9_no_real_instance : rule9.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule10_no_real_instance : rule10.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule11_no_real_instance : rule11.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule12_no_real_instance : rule12.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rule13_no_real_instance : rule13.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

end OSR.Rubi.S4_3_4_2

namespace OSR.Rubi.S4_3_10

theorem rule8_no_real_instance : rule8.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule9_source_no_real_instance : rule9_source.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := sumSq_iff.1 (hc (sumSq "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule9_source, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  simp [intValue?_eq, Interp.real, Interp.withExt, h1, h2] at hv

theorem rule9_sourceNondegenerate_no_real_instance : rule9_sourceNondegenerate.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := sumSq_iff.1 (hc (sumSq "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule9_sourceNondegenerate, rule9_source, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  simp [intValue?_eq, Interp.real, Interp.withExt, h1, h2] at hv

theorem rule10_no_real_instance : rule10.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rule12_source_no_real_instance : rule12_source.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := sumSq_iff.1 (hc (sumSq "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule12_source, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  simp [intValue?_eq, Interp.real, Interp.withExt, h1, h2] at hv

theorem rule13_no_real_instance : rule13.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rule14_no_real_instance : rule14.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rule15_no_real_instance : rule15.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rule21_no_real_instance : rule21.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rule23_no_real_instance : rule23.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := sumSq_iff.1 (hc (sumSq "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule23, DefinedF, evalF, ↓evalF_two, ↓evalF_neg_one, ↓definedF_two, ↓definedF_neg_one] at hv
  simp [intValue?_eq, Interp.real, Interp.withExt, h1, h2] at hv

theorem rule16_no_real_instance : rule16.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem listRule27_no_real_instance : listRule27.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

end OSR.Rubi.S4_3_10

namespace OSR.Rubi.S4_5_1_2

theorem rule40_no_real_instance : rule40.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hq := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hq
  simp [intValue?_eq, Interp.real, Interp.withExt] at hq
  have h3 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_b := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_b
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_b
  simp only [rule40, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k1 : 0 < env "a" + env "b"*Fn.csc (env "e" + env "f"*t) := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "d"*Fn.csc (env "e" + env "f"*t) := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hq] at hv
  have s1 : 1 ≤ (Fn.csc (env "e" + env "f"*t))^2 := by
    have h0 : Real.sin (env "e" + env "f"*t) ≠ 0 := by
      intro h
      simp [Fn.csc, h] at k2
    have : (Fn.csc (env "e" + env "f"*t))^2 = (Real.sin (env "e" + env "f"*t)^2)⁻¹ := by simp [Fn.csc]
    rw [this]
    exact (one_le_inv₀ (by positivity)).2 (Real.sin_sq_le_one _)
  have bd : env "b"*env "d" < 0 := by
    have : env "a"*env "d"*(env "b")⁻¹*(env "b"^2) < 0 := mul_neg_of_neg_of_pos h3.2 (by positivity)
    have e : env "a"*env "d"*(env "b")⁻¹*(env "b"^2) = env "a"*(env "b"*env "d") := by field_simp
    rw [e] at this
    by_contra hh
    nlinarith [mul_nonneg h2.le (not_lt.1 hh)]
  have bs : env "b"*Fn.csc (env "e" + env "f"*t) < 0 := by
    by_contra hh
    nlinarith [mul_nonneg (not_lt.1 hh) k2.le, mul_pos (neg_pos.2 bd) (show 0 < (Fn.csc (env "e" + env "f"*t))^2 by linarith)]
  have : (env "a")^2 ≤ (env "b"*Fn.csc (env "e" + env "f"*t))^2 := by
    have e : (env "a")^2 = (env "b")^2 := by linarith
    rw [e, mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (env "b")) (sub_nonneg.2 s1)]
  nlinarith

end OSR.Rubi.S4_5_1_2

namespace OSR.Rubi.S4_7_7

theorem rule5_no_real_instance : rule5.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hn
  simp [intValue?_eq, Interp.real, Interp.withExt] at hn
  have n_e := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have hn2 : env "n" + 2 ≠ 0 := fun h => hn (by linarith)
  have k : 0 < env "e"^2*(env "n" + 2)^2 := by positivity
  nlinarith [sq_nonneg (env "b"*env "c"*Real.log (env "F"))]

theorem rule6_no_real_instance : rule6.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hn
  simp [intValue?_eq, Interp.real, Interp.withExt] at hn
  have n_e := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have hn2 : env "n" + 2 ≠ 0 := fun h => hn (by linarith)
  have k : 0 < env "e"^2*(env "n" + 2)^2 := by positivity
  nlinarith [sq_nonneg (env "b"*env "c"*Real.log (env "F"))]

theorem rule15_no_real_instance : rule15.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hn
  simp [intValue?_eq, Interp.real, Interp.withExt] at hn
  have n_e := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have hn2 : env "n" - 2 ≠ 0 := fun h => hn (by linarith)
  have k : 0 < env "e"^2*(env "n" - 2)^2 := by positivity
  nlinarith [sq_nonneg (env "b"*env "c"*Real.log (env "F"))]

theorem rule15_nondegenerate_no_real_instance : rule15_nondegenerate.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hn
  simp [intValue?_eq, Interp.real, Interp.withExt] at hn
  have n_e := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have hn2 : env "n" - 2 ≠ 0 := fun h => hn (by linarith)
  have k : 0 < env "e"^2*(env "n" - 2)^2 := by positivity
  nlinarith [sq_nonneg (env "b"*env "c"*Real.log (env "F"))]

theorem rule16_no_real_instance : rule16.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hn
  simp [intValue?_eq, Interp.real, Interp.withExt] at hn
  have n_e := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have hn2 : env "n" - 2 ≠ 0 := fun h => hn (by linarith)
  have k : 0 < env "e"^2*(env "n" - 2)^2 := by positivity
  nlinarith [sq_nonneg (env "b"*env "c"*Real.log (env "F"))]

end OSR.Rubi.S4_7_7

namespace OSR.Rubi.S4_7_8

theorem rule5_no_real_instance : rule5.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have n_b := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_b
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_b
  have k : 0 < env "b"^2*env "d"^2*env "p"^2 := by positivity
  nlinarith [sq_nonneg (env "b")]

theorem rule6_no_real_instance : rule6.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have n_b := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_b
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_b
  have k : 0 < env "b"^2*env "d"^2*env "p"^2 := by positivity
  nlinarith [sq_nonneg (env "b")]

theorem rule17_no_real_instance : rule17.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have n_b := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_b
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_b
  have k : 0 < env "b"^2*env "d"^2*env "p"^2 := by positivity
  nlinarith [sq_nonneg (env "m"+1)]

theorem rule18_no_real_instance : rule18.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have n_b := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_b
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_b
  have k : 0 < env "b"^2*env "d"^2*env "p"^2 := by positivity
  nlinarith [sq_nonneg (env "m"+1)]

end OSR.Rubi.S4_7_8

namespace OSR.Rubi.S4_7_9

theorem rule100_no_real_instance : rule100.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rule100_nondegenerate_no_real_instance : rule100_nondegenerate.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_right "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

end OSR.Rubi.S4_7_9

namespace OSR.Rubi.S4_7_5

theorem rule77_no_real_instance : rule77.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

end OSR.Rubi.S4_7_5
