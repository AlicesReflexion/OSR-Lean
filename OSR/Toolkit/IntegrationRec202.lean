module

public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- Polynomial identity obtained by differentiating the candidate result. -/
theorem rubi1134r15_coefficient {K : Type} [CommRing K]
    (a1 a2 b1 b2 c d m k p x : K)
    (hcross : a2 * b1 + a1 * b2 = 0)
    (hcoef : a1 * a2 * d * (m + 1) -
      b1 * b2 * c * (m + 2 * k * (p + 1) + 1) = 0) :
    c * ((m + 1) * (a1 + b1 * x) * (a2 + b2 * x) +
      (p + 1) * k * x * (b1 * (a2 + b2 * x) + b2 * (a1 + b1 * x))) =
      a1 * a2 * (m + 1) * (c + d * x ^ 2) := by
  linear_combination (c * x * (m + 1 + k * (p + 1))) * hcross - x ^ 2 * hcoef

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
theorem integrationRec202_int_neg_one (I : Interp K) : I.toInt? (-1 : K) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

omit [CharZero K] in
theorem integrationRec202_int_two (I : Interp K) : I.toInt? (2 : K) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

omit [CharZero K] in
theorem integrationRec202_zsucc (a : K) (k : ℤ) (h : a ≠ 0 ∨ 0 ≤ k) : a ^ (k + 1) = a ^ k * a := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast, pow_succ]

omit [CharZero K] in
theorem zdouble (a : K) (k : ℤ) (h : a ≠ 0 ∨ 0 ≤ k) :
    a ^ (2 * k) = a ^ k * a ^ k := by
  rw [show 2 * k = k + k by omega]
  rcases h with h | h
  · exact zpow_add₀ h _ _
  · lift k to ℕ using h
    norm_cast
    exact _root_.pow_add a k k

end

end OSR.Toolkit
