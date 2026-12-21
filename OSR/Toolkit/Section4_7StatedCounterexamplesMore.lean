module

public import OSR.Expr
public import OSR.FractionalPower.RealCounterexample
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem section4_7StatedCounterexamplesMore_not_int (k x : ℤ) (h : k % 2 = 1) : ¬(k / 2 : ℝ) = x := by
  intro h'
  have : k = 2 * x := by exact_mod_cast (by linarith : (k : ℝ) = 2 * x)
  omega

theorem section4_7StatedCounterexamplesMore_halves (x : ℤ) : ¬Interp.real.toInt? (1 / 2) = some x ∧
    ¬Interp.real.toInt? (3 / 2) = some x ∧
    ¬Interp.real.toInt? (5 / 2) = some x ∧
    ¬Interp.real.toInt? (7 / 2) = some x ∧
    ¬Interp.real.toInt? (-(1 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(3 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(5 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(7 / 2)) = some x := by
  simp only [Interp.real, intValue?_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := section4_7StatedCounterexamplesMore_not_int 1 x rfl
    norm_num at h ⊢
    exact h
  · have h := section4_7StatedCounterexamplesMore_not_int 3 x rfl
    norm_num at h ⊢
    exact h
  · have h := section4_7StatedCounterexamplesMore_not_int 5 x rfl
    norm_num at h ⊢
    exact h
  · have h := section4_7StatedCounterexamplesMore_not_int 7 x rfl
    norm_num at h ⊢
    exact h
  · have h := section4_7StatedCounterexamplesMore_not_int (-1) x rfl
    norm_num at h ⊢
    exact h
  · have h := section4_7StatedCounterexamplesMore_not_int (-3) x rfl
    norm_num at h ⊢
    exact h
  · have h := section4_7StatedCounterexamplesMore_not_int (-5) x rfl
    norm_num at h ⊢
    exact h
  · have h := section4_7StatedCounterexamplesMore_not_int (-7) x rfl
    norm_num at h ⊢
    exact h

theorem section4_7StatedCounterexamplesMore_rats : (∃ q : ℚ, (1 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (3 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (5 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (7 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (-(1 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(3 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(5 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(7 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (0 : ℝ) = q) ∧
    (∃ q : ℚ, (1 : ℝ) = q) ∧
    (∃ q : ℚ, (2 : ℝ) = q) ∧
    (∃ q : ℚ, (3 : ℝ) = q) ∧
    (∃ q : ℚ, (4 : ℝ) = q) ∧
    (∃ q : ℚ, (5 : ℝ) = q) ∧
    (∃ q : ℚ, (-1 : ℝ) = q) ∧
    (∃ q : ℚ, (-2 : ℝ) = q) ∧
    (∃ q : ℚ, (-3 : ℝ) = q) ∧
    (∃ q : ℚ, (-4 : ℝ) = q) :=
  ⟨⟨1 / 2, by norm_num⟩,
    ⟨3 / 2, by norm_num⟩,
    ⟨5 / 2, by norm_num⟩,
    ⟨7 / 2, by norm_num⟩,
    ⟨-1 / 2, by norm_num⟩,
    ⟨-3 / 2, by norm_num⟩,
    ⟨-5 / 2, by norm_num⟩,
    ⟨-7 / 2, by norm_num⟩,
    ⟨0, by norm_num⟩,
    ⟨1, by norm_num⟩,
    ⟨2, by norm_num⟩,
    ⟨3, by norm_num⟩,
    ⟨4, by norm_num⟩,
    ⟨5, by norm_num⟩,
    ⟨-1, by norm_num⟩,
    ⟨-2, by norm_num⟩,
    ⟨-3, by norm_num⟩,
    ⟨-4, by norm_num⟩⟩

theorem root_one : Interp.real.root 1 2 = 1 ∧ Interp.real.root 4 2 = 2 := by
  refine ⟨Real.sqrt_one, ?_⟩
  change Real.sqrt 4 = 2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem thirds (x : ℤ) : ¬Interp.real.toInt? (1 / 3) = some x ∧
    ¬Interp.real.toInt? (2 / 3) = some x ∧ ¬Interp.real.toInt? (1 / 4) = some x ∧
    ¬Interp.real.toInt? (3 / 4) = some x ∧ ¬Interp.real.toInt? (5 / 4) = some x ∧
    ¬Interp.real.toInt? 3⁻¹ = some x ∧ ¬Interp.real.toInt? 4⁻¹ = some x := by
  have key : ∀ k n : ℤ, 0 < n → k % n ≠ 0 → ¬((k : ℝ) / n = x) := by
    intro k n hn hk h
    have h1 : (k : ℝ) = x * n := (div_eq_iff (by exact_mod_cast hn.ne')).1 h
    have h2 : k = x * n := by exact_mod_cast h1
    exact hk (by rw [h2, Int.mul_emod_left])
  simp only [Interp.real, intValue?_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using key 1 3 (by norm_num) (by norm_num)
  · simpa using key 2 3 (by norm_num) (by norm_num)
  · simpa using key 1 4 (by norm_num) (by norm_num)
  · simpa using key 3 4 (by norm_num) (by norm_num)
  · simpa using key 5 4 (by norm_num) (by norm_num)
  · simpa using key 1 3 (by norm_num) (by norm_num)
  · simpa using key 1 4 (by norm_num) (by norm_num)

theorem defs_more (x : ℝ) : Interp.real.fnDefined .arcsinh x ∧
    (Interp.real.fnDefined .arctanh x ↔ -1 < x ∧ x < 1) ∧
    (Interp.real.fnDefined .arccosh x ↔ 1 ≤ x) :=
  ⟨trivial, Iff.rfl, Iff.rfl⟩

theorem more_vals : 1 < Fn.csc 1 ∧ Interp.real.fn .arcsinh 0 = 0 ∧
    Interp.real.fn .arctanh 0 = 0 ∧ -1 < (Fn.coth 1)⁻¹ ∧ (Fn.coth 1)⁻¹ < 1 := by
  have h : (Fn.coth 1)⁻¹ = Real.tanh 1 := by rw [Fn.coth, one_div, inv_inv]
  refine ⟨?_, Real.arsinh_zero, Real.artanh_zero, ?_, ?_⟩
  · rw [Fn.csc, one_div]
    exact (one_lt_inv₀ sin_one).2 (Real.sin_lt one_pos)
  · rw [h]
    exact Real.neg_one_lt_tanh 1
  · rw [h]
    exact Real.tanh_lt_one 1

end

end OSR.Toolkit
