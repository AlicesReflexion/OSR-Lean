module

public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.FractionalPower.Toolkit
public import OSR.FractionalPower.TrinomialToolkit
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section1_2_3_4_hasDerivAt_trinomial (a b c : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + b * v ^ N + c * v ^ (2 * N))
      (b * (N * t ^ N / t) + c * (2 * N * (t ^ N) ^ 2 / t)) t := by
  convert (((hasDerivAt_zpow N t (Or.inl ht)).const_mul b).const_add a).add
    ((hasDerivAt_zpow (2 * N) t (Or.inl ht)).const_mul c) using 1
  rw [zpow_sub_one₀ ht, zpow_sub_one₀ ht, mul_comm 2 N, zpow_mul]
  push_cast
  simp only [zpow_ofNat, div_eq_mul_inv]
  ring

theorem hasDerivAt_affineZpow (a b : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + b * v ^ N) (b * (N * t ^ N / t)) t := by
  simpa using section1_2_3_4_hasDerivAt_trinomial a b 0 N ht

theorem hasDerivAt_evenPower (a c : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + c * v ^ (2 * N)) (c * (2 * N * (t ^ N) ^ 2 / t)) t := by
  simpa using section1_2_3_4_hasDerivAt_trinomial a 0 c N ht

end

end OSR.Toolkit
