module

public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem section1_1_3_6_scale_int {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {e x m n : 𝕜} {k : ℤ}
    (he : e ≠ 0) (hn : n = k) (hx : P.powDefined x n) (hm : P.powDefined (e * x) m) :
    P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
      P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n) := by
  subst hn
  rw [K.pow_add_int _ _ _ (mul_ne_zero he (K.ne_zero _ _ hx)), K.pow_int, K.pow_int, mul_zpow]
  exact ⟨K.int_defined _ _ he, zpow_ne_zero _ he, K.shift_defined _ _ _ hm, rfl⟩

omit [CharZero 𝕜] in
theorem lower_int {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {e x m n : 𝕜} {k : ℤ}
    (he : e ≠ 0) (hn : n = k) (hx : P.powDefined x n) (hm : P.powDefined (e * x) m) :
    P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.pow x n ≠ 0 ∧ P.powDefined (e * x) (m + -n) ∧
      P.pow (e * x) (m + -n) = P.pow (e * x) m * (P.pow e n * P.pow x n)⁻¹ := by
  subst hn
  have hx0 := K.ne_zero _ _ hx
  rw [← Int.cast_neg, K.pow_add_int _ _ _ (mul_ne_zero he hx0), K.pow_int, K.pow_int, zpow_neg,
    mul_zpow]
  exact ⟨K.int_defined _ _ he, zpow_ne_zero _ he, zpow_ne_zero _ hx0, K.shift_defined _ _ _ hm, rfl⟩

end

end OSR.Toolkit
