module

public import OSR.Toolkit.NoInstance
public import OSR.Rubi.C5.S5_1_5.Stated
public import OSR.Rubi.C5.S5_3_3.Stated
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Rubi.C5.S5_3_4.Stated2
public import OSR.Rubi.C5.S5_3_6.Proofs1
public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Rubi.C5.S5_3_6.Stated2
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rubi.C5.S5_5_1.Stated

@[expose] public section

/-! # Chapter 5: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi.S5_1_5

theorem rule39_no_real_instance : rule39.NoRealInstance [] := by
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
  simp only [rule39, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 ≤ env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "c"*t ≤ 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "c"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule40_no_real_instance : rule40.NoRealInstance [] := by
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
  simp only [rule40, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 ≤ env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "c"*t ≤ 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "c"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule43_no_real_instance : rule43.NoRealInstance [] := by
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
  simp only [rule43, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 ≤ env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "c"*t ≤ 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "c"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rule44_no_real_instance : rule44.NoRealInstance [] := by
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
  simp only [rule44, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 ≤ env "c"*t := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : env "c"*t ≤ 1 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : (env "c"*t)^2 ≤ 1 := by nlinarith
  exact absurd (nonpos_of_inside (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

end OSR.Rubi.S5_1_5

namespace OSR.Rubi.S5_3_3

theorem rule1_no_real_instance : rule1.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

theorem rule2_no_real_instance : rule2.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

end OSR.Rubi.S5_3_3

namespace OSR.Rubi.S5_3_4

theorem rule1_no_real_instance : rule1.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 8) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

theorem rule1_listRule1_no_real_instance : rule1_listRule1.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 8) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

theorem rule2_no_real_instance : rule2.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  simp only [rule2, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have e0 : env "e" = 0 := by nlinarith [sq_nonneg (env "c"*env "d"), sq_nonneg (env "e")]
  have cd : env "c"*env "d" = 0 := by nlinarith [sq_nonneg (env "c"*env "d"), sq_nonneg (env "e")]
  rcases mul_eq_zero.1 cd with h | h <;> simp [intValue?_eq, Interp.real, Interp.withExt, h, e0] at hv

theorem rule3_no_real_instance : rule3.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

theorem rule4_no_real_instance : rule4.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  simp only [rule4, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have e0 : env "e" = 0 := by nlinarith [sq_nonneg (env "c"*env "d"), sq_nonneg (env "e")]
  have cd : env "c"*env "d" = 0 := by nlinarith [sq_nonneg (env "c"*env "d"), sq_nonneg (env "e")]
  rcases mul_eq_zero.1 cd with h | h <;> simp [intValue?_eq, Interp.real, Interp.withExt, h, e0] at hv

theorem rule6_no_real_instance : rule6.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  simp only [rule6, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have e0 : env "e" = 0 := by nlinarith [sq_nonneg (env "c"*env "d"), sq_nonneg (env "e")]
  have cd : env "c"*env "d" = 0 := by nlinarith [sq_nonneg (env "c"*env "d"), sq_nonneg (env "e")]
  rcases mul_eq_zero.1 cd with h | h <;> simp [intValue?_eq, Interp.real, Interp.withExt, h, e0] at hv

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
  
  exact absurd (nonpos_of_sum h1 (h2.elim le_of_lt fun h => by linarith)) (not_le.2 k)

theorem rule28_no_real_instance : rule28.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  simp only [rule28, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  
  exact absurd (nonpos_of_sum h1 (h2.elim le_of_lt fun h => by linarith)) (not_le.2 k)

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
  
  exact absurd (nonpos_of_sum h1 (h2.elim le_of_lt fun h => by linarith)) (not_le.2 k)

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
  
  exact absurd (nonpos_of_sum h1 (h2.elim le_of_lt fun h => by linarith)) (not_le.2 k)

theorem rule96_no_real_instance : rule96.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  simp only [rule96, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  
  exact absurd (nonpos_of_sum h1 (h2.elim le_of_lt fun h => by linarith)) (not_le.2 k)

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
  
  exact absurd (nonpos_of_sum h1 (h2.elim le_of_lt fun h => by linarith)) (not_le.2 k)

theorem rule127_no_real_instance : rule127.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_g := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_g
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_g
  have k : 0 < env "c"^2*env "f"^2+env "g"^2 := by positivity
  linarith

theorem rule127_listRule115_no_real_instance : rule127_listRule115.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_g := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_g
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_g
  have k : 0 < env "c"^2*env "f"^2+env "g"^2 := by positivity
  linarith

theorem rule128_no_real_instance : rule128.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_g := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_g
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_g
  have k : 0 < env "c"^2*env "f"^2+env "g"^2 := by positivity
  linarith

theorem rule9_no_real_instance : rule9.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 12) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

theorem rule10_no_real_instance : rule10.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 12) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

theorem listRule150_no_real_instance : listRule150.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 12) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

theorem listRule151_no_real_instance : listRule151.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 12) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

end OSR.Rubi.S5_3_4

namespace OSR.Rubi.S5_3_6

theorem rule7_no_real_instance : rule7.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_c := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  have k : 0 < env "c"^2+env "a"^2*env "d"^2 := by positivity
  linarith

theorem rule7_nondegenerate_no_real_instance : rule7_nondegenerate.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_c := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  have k : 0 < env "c"^2+env "a"^2*env "d"^2 := by positivity
  linarith

theorem rule10_no_real_instance : rule10.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_c := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  have k : 0 < env "c"^2+env "a"^2*env "d"^2 := by positivity
  linarith

theorem rule41_no_real_instance : rule41.NoRealInstance [] := by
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
  have n_e := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_e
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_e
  simp only [rule41, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b2 : 0 < env "b"^2 := by positivity
  have p2 : 0 < 1 + env "a"^2 := by positivity
  have e0 : env "e" ≤ 0 := by
    by_contra hh
    have hh := not_le.1 hh
    have c0 : 0 < env "c" := by
      by_contra h
      nlinarith [mul_pos hh p2, mul_nonneg b2.le (neg_nonneg.2 (not_lt.1 h))]
    have := mul_pos c0 (inv_pos.2 p2)
    rcases h3.2 with h | h | h <;> first | linarith | exact n_c h | exact p2.ne' h
  have : env "b"^2*(env "c" + env "d"*t + env "e"*t^2) = env "e"*((env "a" + env "b"*t)^2 + 1) := by linear_combination h2 + env "b"*t*h1
  nlinarith [mul_pos b2 k, mul_nonneg (neg_nonneg.2 e0) (show 0 ≤ (env "a" + env "b"*t)^2 + 1 by positivity)]

theorem rule5_no_real_instance : rule5.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have k : 0 < env "a"^2*env "c"^2+env "d"^2 := by positivity
  linarith

theorem rule6_no_real_instance : rule6.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  have k : 0 < env "a"^2*env "c"^2+env "d"^2 := by positivity
  linarith

theorem rule18_no_real_instance : rule18.NoRealInstance [] := by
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
  simp only [rule18, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  
  exact absurd (nonpos_of_sum h1 (h2.elim le_of_lt fun h => by linarith)) (not_le.2 k)

theorem rule28_no_real_instance : rule28.NoRealInstance [] := by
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
  simp only [rule28, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  
  exact absurd (nonpos_of_sum h1 (h2.elim le_of_lt fun h => by linarith)) (not_le.2 k)

end OSR.Rubi.S5_3_6

namespace OSR.Rubi.S5_3_7

theorem rule53_source_no_real_instance : rule53_source.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rule54_no_real_instance : rule54.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rule55_source_no_real_instance : rule55_source.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rule56_no_real_instance : rule56.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rule61_source_no_real_instance : rule61_source.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rule62_no_real_instance : rule62.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rule63_source_no_real_instance : rule63_source.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rule64_no_real_instance : rule64.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

end OSR.Rubi.S5_3_7

namespace OSR.Rubi.S5_5_1

theorem rule21_no_real_instance : rule21.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hi := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  simp only [rule21, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 ≤ (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "c"*t)⁻¹ ≤ 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv b0 b1 b2
  have hd : env "d" < 0 := by
    by_contra hh
    exact absurd (nonpos_of_outside (by linarith) (not_lt.1 hh) b) (not_le.2 k)
  have he : env "e" ≤ 0 := by
    rcases h2 with (h | h) | (h | h) <;> linarith
  nlinarith [mul_nonneg (sq_nonneg t) (neg_nonneg.2 he)]

theorem rule22_no_real_instance : rule22.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hi := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  simp only [rule22, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 ≤ (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "c"*t)⁻¹ ≤ 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv b0 b1 b2
  have hd : env "d" < 0 := by
    by_contra hh
    exact absurd (nonpos_of_outside (by linarith) (not_lt.1 hh) b) (not_le.2 k)
  have he : env "e" ≤ 0 := by
    rcases h2 with (h | h) | (h | h) <;> linarith
  nlinarith [mul_nonneg (sq_nonneg t) (neg_nonneg.2 he)]

theorem rule31_no_real_instance : rule31.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hi := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  simp only [rule31, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 ≤ (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "c"*t)⁻¹ ≤ 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv b0 b1 b2
  have hd : env "d" < 0 := by
    by_contra hh
    exact absurd (nonpos_of_outside (by linarith) (not_lt.1 hh) b) (not_le.2 k)
  have he : env "e" ≤ 0 := by
    rcases h2 with (h | h) | (h | h) <;> linarith
  nlinarith [mul_nonneg (sq_nonneg t) (neg_nonneg.2 he)]

theorem rule32_no_real_instance : rule32.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hi := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  simp only [rule32, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨i, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq, Interp.real, Interp.withExt, mul_eq_zero.1 hh] at hv
  have b1 : -1 ≤ (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b2 : (env "c"*t)⁻¹ ≤ 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv b0 b1 b2
  have hd : env "d" < 0 := by
    by_contra hh
    exact absurd (nonpos_of_outside (by linarith) (not_lt.1 hh) b) (not_le.2 k)
  have he : env "e" ≤ 0 := by
    rcases h2 with (h | h) | (h | h) <;> linarith
  nlinarith [mul_nonneg (sq_nonneg t) (neg_nonneg.2 he)]

end OSR.Rubi.S5_5_1
