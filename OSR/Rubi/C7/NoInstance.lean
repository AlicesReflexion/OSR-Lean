module

public import OSR.Toolkit.NoInstance
public import OSR.Rubi.C7.S7_1_3.Stated
public import OSR.Rubi.C7.S7_1_4.Stated
public import OSR.Rubi.C7.S7_1_4.Stated2
public import OSR.Rubi.C7.S7_1_5.Stated
public import OSR.Rubi.C7.S7_1_6.Stated
public import OSR.Rubi.C7.S7_1_6.Stated3
public import OSR.Rubi.C7.S7_1_6.Stated5
public import OSR.Rubi.C7.S7_2_5.Stated2
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Rubi.C7.S7_3_4.Stated3
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rubi.C7.S7_3_6.Stated2
public import OSR.Rubi.C7.S7_5_1.Stated

@[expose] public section

/-! # Chapter 7: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi.S7_1_3

theorem rule16_no_real_instance : rule16.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 9) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

theorem rule17_no_real_instance : rule17.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 8) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

end OSR.Rubi.S7_1_3

namespace OSR.Rubi.S7_1_4

theorem rule30_no_real_instance : rule30.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 11) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

theorem rule31_no_real_instance : rule31.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 11) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

end OSR.Rubi.S7_1_4

namespace OSR.Rubi.S7_1_5

theorem rule20_no_real_instance : rule20.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hi := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  simp only [rule20, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  
  exact absurd (nonpos_of_sum h1 (h2.elim le_of_lt fun h => by linarith)) (not_le.2 k)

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
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  
  exact absurd (nonpos_of_sum h1 (h2.elim le_of_lt fun h => by linarith)) (not_le.2 k)

end OSR.Rubi.S7_1_5

namespace OSR.Rubi.S7_1_6

theorem rule6_no_real_instance : rule6.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rule11_no_real_instance : rule11.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rule5_no_real_instance : rule5.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rule5_nondegenerate_no_real_instance : rule5_nondegenerate.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rule8_no_real_instance : rule8.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rule8_nondegenerate_no_real_instance : rule8_nondegenerate.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rule9_no_real_instance : rule9.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rule9_nondegenerate_no_real_instance : rule9_nondegenerate.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rule7_no_real_instance : rule7.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rule10_no_real_instance : rule10.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c")]

end OSR.Rubi.S7_1_6

namespace OSR.Rubi.S7_2_5

theorem rule22_no_real_instance : rule22.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have h3 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have hi := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  simp only [rule22, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k1 : 0 < env "d1" + env "e1"*t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "d2" + env "e2"*t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b : 1 ≤ env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  rw [show env "e1" = env "c"*env "d1" by linarith] at k1
  rw [show env "e2" = -(env "c"*env "d2") by linarith] at k2
  have p1 : 0 < env "d1" := by
    by_contra hh
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hh)) (show 0 ≤ 1 + env "c"*t by linarith)]
  have p2 : env "d2" < 0 := by
    by_contra hh
    nlinarith [mul_nonneg (not_lt.1 hh) (sub_nonneg.2 b)]
  rcases h3 with (h | h) | (h | h) <;> linarith

theorem rule24_no_real_instance : rule24.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have h3 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have hi := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  simp only [rule24, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k1 : 0 < env "d1" + env "e1"*t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "d2" + env "e2"*t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b : 1 ≤ env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  rw [show env "e1" = env "c"*env "d1" by linarith] at k1
  rw [show env "e2" = -(env "c"*env "d2") by linarith] at k2
  have p1 : 0 < env "d1" := by
    by_contra hh
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hh)) (show 0 ≤ 1 + env "c"*t by linarith)]
  have p2 : env "d2" < 0 := by
    by_contra hh
    nlinarith [mul_nonneg (not_lt.1 hh) (sub_nonneg.2 b)]
  rcases h3 with (h | h) | (h | h) <;> linarith

end OSR.Rubi.S7_2_5

namespace OSR.Rubi.S7_3_4

theorem rule26_no_real_instance : rule26.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  simp only [rule26, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv b0 b1.le b2.le
  exact absurd (nonpos_of_outside (by linarith) h2.le b) (not_le.2 k)

theorem rule27_source_no_real_instance : rule27_source.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  simp only [rule27_source, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  have b1 : -1 < env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "c"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "c"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule42_no_real_instance : rule42.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hp := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  simp only [rule42, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "c"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "c"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule94_no_real_instance : rule94.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  simp only [rule94, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv b0 b1.le b2.le
  exact absurd (nonpos_of_outside (by linarith) h2.le b) (not_le.2 k)

theorem rule95_source_no_real_instance : rule95_source.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  simp only [rule95_source, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  have b1 : -1 < env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "c"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "c"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule108_no_real_instance : rule108.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hp := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  simp only [rule108, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "c"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "c"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule137_no_real_instance : rule137.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  simp only [rule137, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv b0 b1.le b2.le
  have d1 : -1 < env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have d2 : env "c"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  nlinarith

theorem rule138_no_real_instance : rule138.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  simp only [rule138, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv b0 b1.le b2.le
  have d1 : -1 < env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have d2 : env "c"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  nlinarith

theorem rule139_no_real_instance : rule139.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  simp only [rule139, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv b0 b1.le b2.le
  have d1 : -1 < env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have d2 : env "c"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  nlinarith

theorem rule24_no_real_instance : rule24.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  simp only [rule24, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv b0 b1.le b2.le
  exact absurd (nonpos_of_outside (by linarith) h2.le b) (not_le.2 k)

theorem rule92_no_real_instance : rule92.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  simp only [rule92, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv b0 b1.le b2.le
  exact absurd (nonpos_of_outside (by linarith) h2.le b) (not_le.2 k)

end OSR.Rubi.S7_3_4

namespace OSR.Rubi.S7_3_6

theorem rule8_no_real_instance : rule8.NoRealInstance [] := by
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
  simp only [rule8, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  have c0 : env "c" ≤ 0 := h2.elim le_of_lt fun h => by linarith
  have : (env "d"*t)^2 ≤ (env "c")^2 := by
    have : (env "d"*t)^2 = env "c"^2*(env "a"*t)^2 := by linear_combination -t^2*h1
    rw [this]; nlinarith [mul_nonneg (sq_nonneg (env "c")) (sub_nonneg.2 b)]
  nlinarith

theorem rule19_exponent_no_real_instance : rule19_exponent.NoRealInstance [] := by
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
  simp only [rule19_exponent, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule20_exponent_no_real_instance : rule20_exponent.NoRealInstance [] := by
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
  simp only [rule20_exponent, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule30_no_real_instance : rule30.NoRealInstance [] := by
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
  simp only [rule30, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule31_no_real_instance : rule31.NoRealInstance [] := by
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
  simp only [rule31, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule37_no_real_instance : rule37.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  simp only [rule37, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*(t^2)⁻¹ := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  have t0 : t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have k2 : 0 < env "c"*t^2 + env "d" := by
    have := mul_pos k (show 0 < t^2 by positivity)
    field_simp at this
    linarith
  have d0 : env "d" < 0 := by
    by_contra hh
    nlinarith [mul_nonneg (sq_nonneg (env "a")) (not_lt.1 hh)]
  nlinarith [mul_nonneg (neg_nonneg.2 d0.le) (sub_nonneg.2 b)]

theorem rule45_no_real_instance : rule45.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hp := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have h3 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_b := hc _ (List.mem_of_getElem? (i := 11) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_b
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_b
  have n_c := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  simp only [rule45, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a" + env "b"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "a" + env "b"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b0 : 0 < env "b"^2 := by positivity
  have q : (env "a" + env "b"*t)^2 < 1 := by nlinarith
  have eq : env "b"^2*(env "c" + env "d"*t + env "e"*t^2) = env "e"*((env "a" + env "b"*t)^2 - 1) := by linear_combination h2 + env "b"*t*h1
  have e0 : env "e" < 0 := by
    by_contra hh
    nlinarith [mul_pos b0 k, mul_nonneg (not_lt.1 hh) (sub_nonneg.2 q.le)]
  have h4 : env "c" * (1 + -env "a"^2)⁻¹ ≤ 0 := by
    rcases h3.2 with h | h | h <;> simp_all [le_of_lt]
  have h5 : 1 + -env "a"^2 ≠ 0 := h3.1
  have h6 : env "c" * (1 + -env "a"^2)⁻¹ = -env "e"/env "b"^2 := by
    field_simp
    linear_combination h2
  have : 0 < -env "e"/env "b"^2 := div_pos (by linarith) b0
  linarith

theorem rule66_no_real_instance : rule66.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hp := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  simp only [rule66, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t⁻¹ := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b0 : env "a"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "a"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "a"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "a"*t)^2 := one_le_sq_of_inv b0 b1.le b2.le
  have t0 : t ≠ 0 := right_ne_zero_of_mul b0
  have c0 : env "c" ≤ 0 := h2.elim le_of_lt fun h => by linarith
  have : (env "d"*t⁻¹)^2 ≤ (env "c")^2 := by
    have e : (env "c")^2 = (env "d"*t⁻¹)^2*(env "a"*t)^2 := by
      field_simp
      linear_combination h1
    rw [e]; nlinarith [mul_nonneg (sq_nonneg (env "d"*t⁻¹)) (sub_nonneg.2 b)]
  nlinarith

theorem rule21_no_real_instance : rule21.NoRealInstance [] := by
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
  simp only [rule21, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule32_no_real_instance : rule32.NoRealInstance [] := by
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
  simp only [rule32, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule34_no_real_instance : rule34.NoRealInstance [] := by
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
  simp only [rule34, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule35_no_real_instance : rule35.NoRealInstance [] := by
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
  simp only [rule35, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule81_no_real_instance : rule81.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hp := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have n_d := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  simp only [rule81, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*(t^2)⁻¹ := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b0 : env "a"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "a"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "a"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "a"*t)^2 := one_le_sq_of_inv b0 b1.le b2.le
  have t0 : t ≠ 0 := right_ne_zero_of_mul b0
  have k2 : 0 < env "c"*t^2 + env "d" := by
    have := mul_pos k (show 0 < t^2 by positivity)
    field_simp at this
    linarith
  have d0 : 0 ≤ env "d" := by
    by_contra hh
    have hh := not_le.1 hh
    have ha : 0 < env "a"^2 := by have := left_ne_zero_of_mul b0; positivity
    nlinarith [mul_pos ha (neg_pos.2 hh), h2.elim le_of_lt fun h => (by linarith : env "c" ≤ 0)]
  nlinarith [mul_nonneg d0 (sub_nonneg.2 b)]

end OSR.Rubi.S7_3_6

namespace OSR.Rubi.S7_5_1

theorem rule19_no_real_instance : rule19.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hi := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  simp only [rule19, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : 1 ≤ (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "c"*t ≤ 1 := by
    rcases one_le_inv_iff₀.1 b1 with ⟨_, h⟩
    exact h
  have b3 : 0 < env "c"*t := (one_le_inv_iff₀.1 b1).1
  have b : (env "c"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) h2.le b) (not_le.2 k)

theorem rule20_no_real_instance : rule20.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have h3 := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  nlinarith [mul_nonneg (sq_nonneg (env "c")) (neg_nonneg.2 h3.le)]

theorem rule29_no_real_instance : rule29.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hi := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  simp only [rule29, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : 1 ≤ (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "c"*t ≤ 1 := by
    rcases one_le_inv_iff₀.1 b1 with ⟨_, h⟩
    exact h
  have b3 : 0 < env "c"*t := (one_le_inv_iff₀.1 b1).1
  have b : (env "c"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) h2.le b) (not_le.2 k)

theorem rule30_no_real_instance : rule30.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have h3 := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  nlinarith [mul_nonneg (sq_nonneg (env "c")) (neg_nonneg.2 h3.le)]

end OSR.Rubi.S7_5_1
