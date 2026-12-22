module

public import OSR.Toolkit.NoInstance
public import OSR.Rubi.C1.S1_1_1_2.Stated
public import OSR.Rubi.C1.S1_1_1_2.Stated2
public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Rubi.C1.S1_1_4_1.Stated
public import OSR.Rubi.C1.S1_2_1_4.Stated2
public import OSR.Rubi.C1.S1_2_1_5.Stated2
public import OSR.Rubi.C1.S1_2_1_7List.Stated2
public import OSR.Rubi.C1.S1_2_1_9.Stated2
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Rubi.C1.S1_4_1.Stated
public import OSR.Rubi.C1.S1_4_3.Stated

@[expose] public section

/-! # Chapter 1: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi.S1_1_1_2

theorem rule24_no_real_instance : rule24.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  replace h1 := h1.2.2
  simp only [Interp.real, Interp.withExt, Int.cast_zero] at h1
  nlinarith [mul_nonneg (sq_nonneg (env "a")) (sq_nonneg (env "b"))]

theorem rule26_no_real_instance : rule26.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  replace h1 := h1.2.2
  simp only [Interp.real, Interp.withExt, Int.cast_zero] at h1
  nlinarith [mul_nonneg (sq_nonneg (env "a")) (sq_nonneg (env "b"))]

theorem rule46_no_real_instance : rule46.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have hp := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have hq := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hq
  simp [intValue?_eq, Interp.real, Interp.withExt] at hq
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have h3 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_b := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_b
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_b
  have n_c := hc _ (List.mem_of_getElem? (i := 8) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  have n_d := hc _ (List.mem_of_getElem? (i := 9) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  simp only [rule46, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k1 : 0 < env "b"*t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "c" + env "d"*t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hq] at hv
  have c0 : env "c" < 0 := by
    rcases h2 with h | h
    · exact h
    · exact absurd h.symm n_c
  have h4 : 0 ≤ env "d"*((env "b")⁻¹*(env "c")⁻¹) := by
    by_contra hh
    simp_all [mul_comm, mul_left_comm, mul_assoc]
    linarith
  have h5 : env "d"*env "b" ≤ 0 := by
    have e : env "d"*env "b" = env "d"*((env "b")⁻¹*(env "c")⁻¹)*(env "b"^2*env "c") := by field_simp
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos h4 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) c0.le)
  nlinarith [mul_pos k1 (show 0 < env "d"*t by linarith), mul_nonneg (neg_nonneg.2 h5) (sq_nonneg t)]

theorem rule47_no_real_instance : rule47.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have hp := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have hq := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hq
  simp [intValue?_eq, Interp.real, Interp.withExt] at hq
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have h3 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_b := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_b
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_b
  have n_c := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  have n_d := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  simp only [rule47, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k1 : 0 < env "b"*t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "c" + env "d"*t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hq] at hv
  have c0 : env "c" < 0 := by
    rcases h2 with h | h
    · exact h
    · exact absurd h.symm n_c
  have h4 : 0 ≤ env "d"*((env "b")⁻¹*(env "c")⁻¹) := by
    by_contra hh
    simp_all [mul_comm, mul_left_comm, mul_assoc]
    linarith
  have h5 : env "d"*env "b" ≤ 0 := by
    have e : env "d"*env "b" = env "d"*((env "b")⁻¹*(env "c")⁻¹)*(env "b"^2*env "c") := by field_simp
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos h4 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) c0.le)
  nlinarith [mul_pos k1 (show 0 < env "d"*t by linarith), mul_nonneg (neg_nonneg.2 h5) (sq_nonneg t)]

end OSR.Rubi.S1_1_1_2

namespace OSR.Rubi.S1_1_2_2

theorem rule28_no_real_instance : rule28.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have h3 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have h4 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h4
  simp [intValue?_eq, Interp.real, Interp.withExt] at h4
  have h5 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h5
  simp [intValue?_eq, Interp.real, Interp.withExt] at h5
  obtain ⟨m, hm⟩ := h4
  obtain ⟨n, hn⟩ := h5
  rw [hm] at hn
  have e2 : 2 * env "p" = ((2 * n - m - 1 : ℤ) : ℝ) := by push_cast; linarith
  have l : -2 < 2 * n - m - 1 := by exact_mod_cast (show ((-2 : ℤ) : ℝ) < ((2 * n - m - 1 : ℤ) : ℝ) by rw [← e2]; push_cast; linarith)
  have u : 2 * n - m - 1 < 0 := by exact_mod_cast (show ((2 * n - m - 1 : ℤ) : ℝ) < ((0 : ℤ) : ℝ) by rw [← e2]; push_cast; linarith)
  have e3 : 2 * n - m - 1 = -1 := by omega
  rw [e3] at e2
  exact h3 (by push_cast at e2; linarith)

end OSR.Rubi.S1_1_2_2

namespace OSR.Rubi.S1_1_4_1

theorem rule4_no_real_instance : rule4.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have h3 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  nlinarith [mul_pos h1 h2]

end OSR.Rubi.S1_1_4_1

namespace OSR.Rubi.S1_2_1_4

theorem rule3_no_real_instance : rule3.NoRealInstance [] := by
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
  have hq := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hq
  simp [intValue?_eq, Interp.real, Interp.withExt] at hq
  have h3 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_a := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_a
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_a
  have n_c := hc _ (List.mem_of_getElem? (i := 8) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  have n_f := hc _ (List.mem_of_getElem? (i := 11) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_f
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_f
  simp only [rule3, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k1 : 0 < env "a" + env "b"*t + env "c"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "d" + env "e"*t + env "f"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hq] at hv
  have h4 : env "c" * (env "f")⁻¹ < 0 := by
    have : env "c" * (env "f")⁻¹ ≠ 0 := mul_ne_zero n_c (inv_ne_zero n_f)
    rcases h3.2 with h | h
    · exact h
    · simp_all
  have eq : env "f"*(env "a" + env "b"*t + env "c"*t^2) = env "c"*(env "d" + env "e"*t + env "f"*t^2) := by
    have : env "a"*(env "f"*(env "a" + env "b"*t + env "c"*t^2) - env "c"*(env "d" + env "e"*t + env "f"*t^2)) = 0 := by
      linear_combination (-env "a" - env "b"*t)*h1 + env "c"*t*h2
    have := (mul_eq_zero.1 this).resolve_left n_a
    linarith
  have eq2 : env "a" + env "b"*t + env "c"*t^2 = env "c"*(env "f")⁻¹*(env "d" + env "e"*t + env "f"*t^2) := by
    field_simp
    linarith
  nlinarith [mul_pos (neg_pos.2 h4) k2]

end OSR.Rubi.S1_2_1_4

namespace OSR.Rubi.S1_2_1_5

theorem rule2_no_real_instance : rule2.NoRealInstance [] := by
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
  have hq := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hq
  simp [intValue?_eq, Interp.real, Interp.withExt] at hq
  have h3 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_a := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_a
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_a
  have n_c := hc _ (List.mem_of_getElem? (i := 9) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  have n_f := hc _ (List.mem_of_getElem? (i := 12) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_f
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_f
  simp only [rule2, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k1 : 0 < env "a" + env "b"*t + env "c"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "d" + env "e"*t + env "f"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hq] at hv
  have h4 : env "c" * (env "f")⁻¹ < 0 := by
    have : env "c" * (env "f")⁻¹ ≠ 0 := mul_ne_zero n_c (inv_ne_zero n_f)
    rcases h3.2 with h | h
    · exact h
    · simp_all
  have eq : env "f"*(env "a" + env "b"*t + env "c"*t^2) = env "c"*(env "d" + env "e"*t + env "f"*t^2) := by
    have : env "a"*(env "f"*(env "a" + env "b"*t + env "c"*t^2) - env "c"*(env "d" + env "e"*t + env "f"*t^2)) = 0 := by
      linear_combination (-env "a" - env "b"*t)*h1 + env "c"*t*h2
    have := (mul_eq_zero.1 this).resolve_left n_a
    linarith
  have eq2 : env "a" + env "b"*t + env "c"*t^2 = env "c"*(env "f")⁻¹*(env "d" + env "e"*t + env "f"*t^2) := by
    field_simp
    linarith
  nlinarith [mul_pos (neg_pos.2 h4) k2]

end OSR.Rubi.S1_2_1_5

namespace OSR.Rubi.S1_2_1_7List

theorem listRule3_no_real_instance : listRule3.NoRealInstance [] := by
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
  have hq := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hq
  simp [intValue?_eq, Interp.real, Interp.withExt] at hq
  have h3 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_a := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_a
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_a
  have n_c := hc _ (List.mem_of_getElem? (i := 8) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  have n_f := hc _ (List.mem_of_getElem? (i := 11) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_f
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_f
  simp only [listRule3, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k1 : 0 < env "a" + env "b"*t + env "c"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "d" + env "e"*t + env "f"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hq] at hv
  have h4 : env "c" * (env "f")⁻¹ < 0 := by
    have : env "c" * (env "f")⁻¹ ≠ 0 := mul_ne_zero n_c (inv_ne_zero n_f)
    rcases h3.2 with h | h
    · exact h
    · simp_all
  have eq : env "f"*(env "a" + env "b"*t + env "c"*t^2) = env "c"*(env "d" + env "e"*t + env "f"*t^2) := by
    have : env "a"*(env "f"*(env "a" + env "b"*t + env "c"*t^2) - env "c"*(env "d" + env "e"*t + env "f"*t^2)) = 0 := by
      linear_combination (-env "a" - env "b"*t)*h1 + env "c"*t*h2
    have := (mul_eq_zero.1 this).resolve_left n_a
    linarith
  have eq2 : env "a" + env "b"*t + env "c"*t^2 = env "c"*(env "f")⁻¹*(env "d" + env "e"*t + env "f"*t^2) := by
    field_simp
    linarith
  nlinarith [mul_pos (neg_pos.2 h4) k2]

theorem listRule4_no_real_instance : listRule4.NoRealInstance [] := by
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
  have hq := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hq
  simp [intValue?_eq, Interp.real, Interp.withExt] at hq
  have h3 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_a := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_a
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_a
  have n_c := hc _ (List.mem_of_getElem? (i := 8) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  have n_f := hc _ (List.mem_of_getElem? (i := 11) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_f
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_f
  simp only [listRule4, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k1 : 0 < env "a" + env "b"*t + env "c"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "d" + env "e"*t + env "f"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hq] at hv
  have h4 : env "c" * (env "f")⁻¹ < 0 := by
    have : env "c" * (env "f")⁻¹ ≠ 0 := mul_ne_zero n_c (inv_ne_zero n_f)
    rcases h3.2 with h | h
    · exact h
    · simp_all
  have eq : env "f"*(env "a" + env "b"*t + env "c"*t^2) = env "c"*(env "d" + env "e"*t + env "f"*t^2) := by
    have : env "a"*(env "f"*(env "a" + env "b"*t + env "c"*t^2) - env "c"*(env "d" + env "e"*t + env "f"*t^2)) = 0 := by
      linear_combination (-env "a" - env "b"*t)*h1 + env "c"*t*h2
    have := (mul_eq_zero.1 this).resolve_left n_a
    linarith
  have eq2 : env "a" + env "b"*t + env "c"*t^2 = env "c"*(env "f")⁻¹*(env "d" + env "e"*t + env "f"*t^2) := by
    field_simp
    linarith
  nlinarith [mul_pos (neg_pos.2 h4) k2]

end OSR.Rubi.S1_2_1_7List

namespace OSR.Rubi.S1_2_1_9

theorem rule2_no_real_instance : rule2.NoRealInstance rule2.heads := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hp := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have hq := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hq
  simp [intValue?_eq, Interp.real, Interp.withExt] at hq
  have h3 := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_a := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_a
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_a
  have n_c := hc _ (List.mem_of_getElem? (i := 9) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  have n_f := hc _ (List.mem_of_getElem? (i := 12) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_f
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_f
  simp only [rule2, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k1 : 0 < env "a" + env "b"*t + env "c"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "d" + env "e"*t + env "f"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hq] at hv
  have h4 : env "c" * (env "f")⁻¹ < 0 := by
    have : env "c" * (env "f")⁻¹ ≠ 0 := mul_ne_zero n_c (inv_ne_zero n_f)
    rcases h3.2 with h | h
    · exact h
    · simp_all
  have eq : env "f"*(env "a" + env "b"*t + env "c"*t^2) = env "c"*(env "d" + env "e"*t + env "f"*t^2) := by
    have : env "a"*(env "f"*(env "a" + env "b"*t + env "c"*t^2) - env "c"*(env "d" + env "e"*t + env "f"*t^2)) = 0 := by
      linear_combination (-env "a" - env "b"*t)*h1 + env "c"*t*h2
    have := (mul_eq_zero.1 this).resolve_left n_a
    linarith
  have eq2 : env "a" + env "b"*t + env "c"*t^2 = env "c"*(env "f")⁻¹*(env "d" + env "e"*t + env "f"*t^2) := by
    field_simp
    linarith
  nlinarith [mul_pos (neg_pos.2 h4) k2]

end OSR.Rubi.S1_2_1_9

namespace OSR.Rubi.S1_2_2_1

theorem rule13_no_real_instance : rule13.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have h3 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_a := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_a
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_a
  have n_c := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  have ha' : env "a" < 0 := lt_of_le_of_ne (by rcases h2 with h | h <;> linarith) n_a
  have hc' : env "c" < 0 := lt_of_le_of_ne (by rcases h3 with (h | h) | (h | h) <;> linarith) n_c
  have := mul_pos_of_neg_of_neg hc' (inv_neg''.2 ha')
  linarith

end OSR.Rubi.S1_2_2_1

namespace OSR.Rubi.S1_4_1

theorem rule14_no_real_instance : rule14.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hp
  simp [intValue?_eq, Interp.real, Interp.withExt] at hp
  have hq := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hq
  simp [intValue?_eq, Interp.real, Interp.withExt] at hq
  have h3 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_b := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_b
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_b
  have n_d := hc _ (List.mem_of_getElem? (i := 10) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_d
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_d
  simp only [rule14, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  have k1 : 0 < env "a" + env "b"*env "v" := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "c" + env "d"*env "v" := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hq] at hv
  have h4 : env "b" * (env "d")⁻¹ ≤ 0 := by
    rcases h3.2 with h | h
    · exact h.le
    · simp_all
  have eq2 : env "a" + env "b"*env "v" = env "b"*(env "d")⁻¹*(env "c" + env "d"*env "v") := by
    field_simp
    linear_combination -h1
  nlinarith [mul_nonneg (neg_nonneg.2 h4) k2.le]

end OSR.Rubi.S1_4_1

namespace OSR.Rubi.S1_4_3

theorem rule23_miscellaneous_no_real_instance : rule23_miscellaneous.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hi := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  have h3 := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_i := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_i
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_i
  have n_c := hc _ (List.mem_of_getElem? (i := 12) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  simp only [rule23_miscellaneous, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨j, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k1 : 0 < env "g" + env "h"*t + env "i"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 ≤ env "a" + env "b"*t + env "c"*t^2 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have h4 : env "i" * (env "c")⁻¹ ≤ 0 := by
    rcases h3.2 with h | h
    · exact h.le
    · simp_all
  have eq2 : env "g" + env "h"*t + env "i"*t^2 = env "i"*(env "c")⁻¹*(env "a" + env "b"*t + env "c"*t^2) := by
    field_simp
    linear_combination h1 + t*h2
  nlinarith [mul_nonneg (neg_nonneg.2 h4) k2]

theorem rule24_miscellaneous_no_real_instance : rule24_miscellaneous.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hi := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  have h3 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_i := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_i
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_i
  have n_c := hc _ (List.mem_of_getElem? (i := 11) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  simp only [rule24_miscellaneous, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨j, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k1 : 0 < env "g" + env "i"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 ≤ env "a" + env "c"*t^2 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have h4 : env "i" * (env "c")⁻¹ ≤ 0 := by
    rcases h3.2 with h | h
    · exact h.le
    · simp_all
  have eq2 : env "g" + env "i"*t^2 = env "i"*(env "c")⁻¹*(env "a" + env "c"*t^2) := by
    field_simp
    linear_combination h1
  nlinarith [mul_nonneg (neg_nonneg.2 h4) k2]

theorem rule25_miscellaneous_no_real_instance : rule25_miscellaneous.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h2
  simp [intValue?_eq, Interp.real, Interp.withExt] at h2
  have hi := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  have h3 := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_i := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_i
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_i
  have n_c := hc _ (List.mem_of_getElem? (i := 12) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  simp only [rule25_miscellaneous, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨j, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k1 : 0 < env "g" + env "h"*t + env "i"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 ≤ env "a" + env "b"*t + env "c"*t^2 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have h4 : env "i" * (env "c")⁻¹ ≤ 0 := by
    rcases h3.2 with h | h
    · exact h.le
    · simp_all
  have eq2 : env "g" + env "h"*t + env "i"*t^2 = env "i"*(env "c")⁻¹*(env "a" + env "b"*t + env "c"*t^2) := by
    field_simp
    linear_combination h1 + t*h2
  nlinarith [mul_nonneg (neg_nonneg.2 h4) k2]

theorem rule26_miscellaneous_no_real_instance : rule26_miscellaneous.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h1
  simp [intValue?_eq, Interp.real, Interp.withExt] at h1
  have hi := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hi
  simp [intValue?_eq, Interp.real, Interp.withExt] at hi
  have h3 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at h3
  simp [intValue?_eq, Interp.real, Interp.withExt] at h3
  have n_i := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_i
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_i
  have n_c := hc _ (List.mem_of_getElem? (i := 11) rfl)
  simp only [CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at n_c
  simp [intValue?_eq, Interp.real, Interp.withExt] at n_c
  simp only [rule26_miscellaneous, CondF, DefinedF, evalF, ↓evalF_two, ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  obtain ⟨j, hi⟩ := hi
  have hp := not_int_of_half hi (by norm_num)
  have k1 : 0 < env "g" + env "i"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 ≤ env "a" + env "c"*t^2 := by
    by_contra hh
    simp [intValue?_eq, Interp.real, Interp.withExt, hh] at hv
  have h4 : env "i" * (env "c")⁻¹ ≤ 0 := by
    rcases h3.2 with h | h
    · exact h.le
    · simp_all
  have eq2 : env "g" + env "i"*t^2 = env "i"*(env "c")⁻¹*(env "a" + env "c"*t^2) := by
    field_simp
    linear_combination h1
  nlinarith [mul_nonneg (neg_nonneg.2 h4) k2]

end OSR.Rubi.S1_4_3

/-! ### Conditions that contradict each other over ℂ as well -/

/-- An integer strictly between `-2` and `0`. -/
private theorem half_of_int {p : ℂ} {m k : ℤ} (h1 : -1 < p.re) (h2 : p.re < 0)
    (h : p + ((m : ℂ) + 1) * 2⁻¹ = k) : p = -2⁻¹ := by
  have e : 2 * p = ((2 * k - m - 1 : ℤ) : ℂ) := by push_cast; linear_combination 2 * h
  have er : 2 * p.re = ((2 * k - m - 1 : ℤ) : ℝ) := by
    have := congrArg Complex.re e
    simpa only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.intCast_re] using this
  have l : -2 < 2 * k - m - 1 := by
    exact_mod_cast (show ((-2 : ℤ) : ℝ) < ((2 * k - m - 1 : ℤ) : ℝ) by
      rw [← er]; push_cast; linarith)
  have u : 2 * k - m - 1 < 0 := by
    exact_mod_cast (show ((2 * k - m - 1 : ℤ) : ℝ) < ((0 : ℤ) : ℝ) by
      rw [← er]; push_cast; linarith)
  have e3 : 2 * k - m - 1 = -1 := by omega
  rw [e3] at e
  push_cast at e
  linear_combination e / 2

private theorem quotient_pos {a c : ℂ} (ha : ¬a = 0) (hc : ¬c = 0)
    (h1 : c.re * (a.re / Complex.normSq a) < c.im * (-a.im / Complex.normSq a)) (h2 : a.im = 0 ∧ a.re < 0 ∨ 0 = a)
    (h3 : (a.im = 0 ∧ 0 < a.re ∨ a = 0) ∨ c.im = 0 ∧ c.re < 0 ∨ 0 = c) : False := by
  have a1 := h2.resolve_right fun h => ha h.symm
  have c1 := (h3.resolve_left fun h => h.elim (fun h => by linarith [a1.2, h.2]) ha).resolve_right
    fun h => hc h.symm
  have hn : 0 < Complex.normSq a := Complex.normSq_pos.2 ha
  rw [c1.1, zero_mul] at h1
  have := mul_pos_of_neg_of_neg c1.2 (div_neg_of_neg_of_pos a1.2 hn)
  linarith

private theorem iv1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by simp)

private theorem iv2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by simp)

theorem OSR.Rubi.S1_1_2_2.rule28_no_complex_instance :
    OSR.Rubi.S1_1_2_2.rule28.NoComplexInstance [] := by
  intro E _ env
  constructor <;> intro hc
  · simp [OSR.Rubi.S1_1_2_2.rule28, Cond.Holds, Defined, eval, intValue?_eq, iv1, Interp.complex,
      Interp.withExt] at hc
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, h3, ⟨m, hm⟩, ⟨k, hk⟩, -⟩ := hc
    rw [hm] at hk
    exact h3 (half_of_int h1 h2 hk)
  · simp [OSR.Rubi.S1_1_2_2.rule28, CondF, DefinedF, evalF, intValue?_eq, Complex.cpow_neg_one, Interp.complex,
      Interp.withExt, PowerExt.complexWith] at hc
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, h3, ⟨m, hm⟩, ⟨k, hk⟩, -⟩ := hc
    rw [hm] at hk
    exact h3 (half_of_int h1 h2 hk)

theorem OSR.Rubi.S1_1_4_1.rule4_no_complex_instance :
    OSR.Rubi.S1_1_4_1.rule4.NoComplexInstance [] := by
  intro E _ env
  constructor <;> intro hc
  · simp [OSR.Rubi.S1_1_4_1.rule4, Cond.Holds, Defined, eval, intValue?_eq, Interp.complex,
      Interp.withExt] at hc
    obtain ⟨-, ⟨hj, h1⟩, -, ⟨-, h2⟩, -, h3⟩ := hc
    rw [hj] at h3
    nlinarith [mul_pos h1 h2]
  · simp [OSR.Rubi.S1_1_4_1.rule4, CondF, DefinedF, evalF, intValue?_eq, Complex.cpow_neg_one, Interp.complex,
      Interp.withExt, PowerExt.complexWith] at hc
    obtain ⟨-, ⟨hj, h1⟩, -, ⟨-, h2⟩, -, h3⟩ := hc
    rw [hj] at h3
    nlinarith [mul_pos h1 h2]

theorem OSR.Rubi.S1_2_2_1.rule13_no_complex_instance :
    OSR.Rubi.S1_2_2_1.rule13.NoComplexInstance [] := by
  intro E _ env
  constructor <;> intro hc
  · simp [OSR.Rubi.S1_2_2_1.rule13, Cond.Holds, Defined, eval, intValue?_eq, iv1, iv2, Interp.complex,
      Interp.withExt] at hc
    obtain ⟨-, h1, h2, h3, -, -, ha, hc'⟩ := hc
    exact quotient_pos ha hc' h1.2.2 h2 h3
  · simp [OSR.Rubi.S1_2_2_1.rule13, CondF, DefinedF, evalF, intValue?_eq, Complex.cpow_neg_one, Interp.complex,
      Interp.withExt, PowerExt.complexWith] at hc
    obtain ⟨-, ⟨-, h1⟩, h2, h3, -, -, ha, hc'⟩ := hc
    exact quotient_pos ha hc' h1.2 h2 h3
