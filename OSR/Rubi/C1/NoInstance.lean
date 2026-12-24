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
