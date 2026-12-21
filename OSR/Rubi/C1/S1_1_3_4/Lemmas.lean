module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1StatedRewrites
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.BinomialSplit
public import OSR.Toolkit.Statements.MixedTransfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_4

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `x^(m + n k) = x^m (x^n)^k` where `x^m` and `x^n` are defined, for an integer `k`. -/
theorem pow_add_mul {x m n : ℝ} (k : ℤ) (hm : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, m = j)
    (hn : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) : x ^ (m + n * k) = x ^ m * (x ^ n) ^ k := by
  rcases hm with hx | ⟨hx, j, rfl⟩
  · rw [Real.rpow_add hx, Toolkit.section1StatedRewrites_pow_mul_int k (Or.inl hx)]
  rcases hn with hx' | ⟨-, i, rfl⟩
  · rw [Real.rpow_add hx', Toolkit.section1StatedRewrites_pow_mul_int k (Or.inl hx')]
  rw [show (j : ℝ) + i * k = ((j + i * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
    Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ hx, zpow_mul]

/-- `x^(m + n k)` is defined where `x^m` and `x^n` are, for an integer `k`. -/
theorem def_add_mul {x m n : ℝ} (k : ℤ) (hm : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, m = j)
    (hn : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, m + n * k = j := by
  rcases hm with hx | ⟨hx, j, rfl⟩
  · exact Or.inl hx
  rcases hn with hx' | ⟨-, i, rfl⟩
  · exact Or.inl hx'
  exact Or.inr ⟨hx, j + i * k, by push_cast; ring⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.monomial _root_.OSR.Toolkit.Statements.factor _root_.OSR.Toolkit.Statements.scaled
  _root_.OSR.Toolkit.Statements.binomialBody _root_.OSR.Toolkit.Statements.binomialInts
  _root_.OSR.Rubi.S1_1_3_4.rule55
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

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

theorem not_int {x : 𝕜} (q d : ℤ) (hx : (d : 𝕜) * x = q) (hd : ¬d ∣ q) :
    ¬∃ k : ℤ, x = k := by
  rintro ⟨k, rfl⟩
  exact hd ⟨k, by exact_mod_cast hx.symm⟩

end

end OSR.Rubi.S1_1_3_4
