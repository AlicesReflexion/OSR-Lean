module

public import OSR.Toolkit.NoInstance
public import OSR.Rubi.C3.S3_1_4.Stated

@[expose] public section

/-! # Chapter 3: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi.S3_1_4

theorem rule8_no_real_instance : rule8.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hp := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have h2 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  simp only [rule8, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have hq : ∀ k : ℤ, ¬ env "r" = k := fun k h => hp (k - 1) (by rw [h1, h]; push_cast; ring)
  have k1 : 0 < env "f"*t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hq] at hv
  have : env "f" ≤ 0 := h2.elim le_of_lt fun h => by linarith
  nlinarith [mul_nonneg (neg_nonneg.2 this) k2.le]

end OSR.Rubi.S3_1_4
