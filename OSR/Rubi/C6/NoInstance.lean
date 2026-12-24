module

public import OSR.Toolkit.NoInstance
public import OSR.Rubi.C6.S6_7_7.Stated
public import OSR.Rubi.C6.S6_7_9.Stated

@[expose] public section

/-! # Chapter 6: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi.S6_7_7

theorem rule25_no_real_instance : rule25.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_right "f" "g" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rule28_no_real_instance : rule28.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_right "f" "g" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rule31_no_real_instance : rule31.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_right "f" "g" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rule34_no_real_instance : rule34.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := sumSq_iff.1 (hc (sumSq "f" "g") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule34, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  simp [intValue?_eq, Interp.real, Interp.withExt, h1, h2] at hv

end OSR.Rubi.S6_7_7

namespace OSR.Rubi.S6_7_9

theorem rule3_source_no_real_instance : rule3_source.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := sumSq_iff.1 (hc (sumSq "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule3_source, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  simp [intValue?_eq, Interp.real, Interp.withExt, h1, h2] at hv

theorem rule7_no_real_instance : rule7.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := sumSq_iff.1 (hc (sumSq "a" "b") (List.mem_of_getElem? (i := 2) rfl))
  simp only [rule7, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  simp [intValue?_eq, Interp.real, Interp.withExt, h1, h2] at hv

theorem rule15_no_real_instance : rule15.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := sumSq_iff.1 (hc (sumSq "a" "b") (List.mem_of_getElem? (i := 2) rfl))
  simp only [rule15, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  simp [intValue?_eq, Interp.real, Interp.withExt, h1, h2] at hv

end OSR.Rubi.S6_7_9
