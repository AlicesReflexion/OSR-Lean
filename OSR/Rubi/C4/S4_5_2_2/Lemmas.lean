module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.IntegrationFindings
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_2_2

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

end OSR.Rubi.S4_5_2_2
