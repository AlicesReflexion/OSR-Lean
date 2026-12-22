module

public import OSR.Toolkit.NoInstance
public import OSR.Rubi.C8.S8_1.Stated
public import OSR.Rubi.C8.S8_2.Stated

@[expose] public section

/-! # Chapter 8: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi.S8_1

theorem rule56_no_real_instance : rule56.NoRealInstance rule56.heads := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have k : 0 < env "d"^2 := by positivity
  have k2 : 0 ≤ env "b"^4 := by positivity
  nlinarith

theorem rule57_no_real_instance : rule57.NoRealInstance rule57.heads := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have k : 0 < env "d"^2 := by positivity
  have k2 : 0 ≤ env "b"^4 := by positivity
  nlinarith

theorem rule58_no_real_instance : rule58.NoRealInstance rule58.heads := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have k : 0 < env "d"^2 := by positivity
  have k2 : 0 ≤ env "b"^4 := by positivity
  nlinarith

theorem rule59_no_real_instance : rule59.NoRealInstance rule59.heads := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have k : 0 < env "d"^2 := by positivity
  have k2 : 0 ≤ env "b"^4 := by positivity
  nlinarith

theorem rule60_no_real_instance : rule60.NoRealInstance rule60.heads := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have k : 0 < env "d"^2 := by positivity
  have k2 : 0 ≤ env "b"^4 := by positivity
  nlinarith

theorem rule61_no_real_instance : rule61.NoRealInstance rule61.heads := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have k : 0 < env "d"^2 := by positivity
  have k2 : 0 ≤ env "b"^4 := by positivity
  nlinarith

end OSR.Rubi.S8_1

namespace OSR.Rubi.S8_2

theorem rule19_no_real_instance : rule19.NoRealInstance rule19.heads := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have k : 0 < env "d"^2 := by positivity
  have k2 : 0 ≤ Real.pi^2*env "b"^4 := by positivity
  nlinarith

theorem rule20_no_real_instance : rule20.NoRealInstance rule20.heads := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have k : 0 < env "d"^2 := by positivity
  have k2 : 0 ≤ Real.pi^2*env "b"^4 := by positivity
  nlinarith

end OSR.Rubi.S8_2
