module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C1.S1_2_3_2.Stated
public import OSR.Rubi.C1.S1_2_3_5.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem zmerge {K : Type} [Field K] (X : K) (j k : ℤ) (h : X ≠ 0 ∨ (0 ≤ j ∧ 0 ≤ k)) :
    X ^ j * X ^ k = X ^ (j + k) := by
  rcases h with h | ⟨hj, hk⟩
  · rw [zpow_add₀ h]
  · lift j to ℕ using hj
    lift k to ℕ using hk
    rw [show ((j : ℤ) + k) = ((j + k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      zpow_natCast, pow_add]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_2_3_2.rule14 _root_.OSR.Rubi.S1_2_3_2.rule22
  _root_.OSR.Rubi.S1_2_3_2.rule17 _root_.OSR.Rubi.S1_2_3_2.rule20 _root_.OSR.Rubi.S1_2_3_5.rule2
  _root_.OSR.Rubi.S1_2_3_5.rule3 _root_.OSR.Rubi.S1_2_3_5.rule5 _root_.OSR.Rubi.S1_2_3_5.rule6
  _root_.OSR.Rubi.S1_2_3_5.rule7 _root_.OSR.Rubi.S1_2_3_5.rule8
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_combine (u m n : ℝ) (k : ℤ) (hm : PowerExt.real.powDefined u m)
    (hn : PowerExt.real.powDefined u n) : PowerExt.real.powDefined u (m + n * k) ∧
    PowerExt.real.pow u (m + n * k) = PowerExt.real.pow u m * PowerExt.real.pow u n ^ k := by
  by_cases hu : 0 < u
  · exact ⟨Or.inl hu, (Real.rpow_add hu _ _).trans (by rw [Real.rpow_mul_intCast hu.le]; rfl)⟩
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  refine ⟨Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩, ?_⟩
  rw [← Int.cast_mul, ← Int.cast_add]
  simp only [PowerCalc.real.pow_int]
  rw [zpow_add₀ h0, zpow_mul]

theorem complex_combine (u m n : ℂ) (k : ℤ) (hm : PowerExt.complex.powDefined u m)
    (hn : PowerExt.complex.powDefined u n) : PowerExt.complex.powDefined u (m + n * k) ∧
    PowerExt.complex.pow u (m + n * k) =
      PowerExt.complex.pow u m * PowerExt.complex.pow u n ^ k := by
  refine ⟨?_, (Complex.cpow_add _ _ (PowerCalc.complex.ne_zero _ _ hm)).trans
    (by rw [mul_comm n, Complex.cpow_int_mul]; rfl)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩

end

end OSR.Rubi.S1_2_3
