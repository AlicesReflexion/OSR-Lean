module

public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- Polynomial identity used by the integration-by-parts rule. -/
theorem rubi1113r19_coefficient {K : Type} [CommRing K]
    (a b c d e f n p x : K) :
    b * (b * (c + d * x) * (e + f * x) +
      (a + b * x) * d * (n + 1) * (e + f * x) +
      (a + b * x) * f * (p + 1) * (c + d * x)) +
      (a ^ 2 * d * f * (n + p + 3) -
        b * (b * c * e + a * (d * e * (n + 1) + c * f * (p + 1))) +
        b * (a * d * f * (n + p + 4) -
          b * (d * e * (n + 2) + c * f * (p + 2))) * x) =
      d * f * (n + p + 3) * (a + b * x) ^ 2 := by
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem integrationRec201_int_neg_one (I : Interp K) : I.toInt? (-1 : K) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec201_int_two (I : Interp K) : I.toInt? (2 : K) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec201_zsucc (a : K) (k : ℤ) (h : a ≠ 0 ∨ 0 ≤ k) : a ^ (k + 1) = a ^ k * a := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast, pow_succ]

end

end OSR.Toolkit
