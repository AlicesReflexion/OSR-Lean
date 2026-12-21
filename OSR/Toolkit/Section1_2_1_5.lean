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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- For an integer `k`, `l m = n q` moves the factor `l^k m^k` over to `q`. -/
theorem transfer {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {l m n q p : 𝕜}
    {k : ℤ} (h : l * m = n * q) (hl : P.powDefined l k) (hm : P.powDefined m k)
    (hq : P.powDefined q p) : P.powDefined n k ∧ P.powDefined q (k + p) ∧
      P.pow n k * P.pow q (k + p) = P.pow l k * P.pow m k * P.pow q p := by
  have hq0 := K.ne_zero _ _ hq
  have hn0 : n ≠ 0 := left_ne_zero_of_mul (h ▸ mul_ne_zero (K.ne_zero _ _ hl) (K.ne_zero _ _ hm))
  refine ⟨K.int_defined n k hn0, K.defined_of_eq k hq (add_comm _ _), ?_⟩
  rw [K.pow_eq k hq0 (add_comm _ _), K.pow_int, K.pow_int, K.pow_int, ← mul_zpow, h, mul_zpow]
  ring

theorem cubic {a b c d e f g h : 𝕜} (ha : a ≠ 0) (hc : c ≠ 0)
    (h1 : c * g ^ 2 + -(b * g * h) + a * h ^ 2 = 0)
    (h2 : c ^ 2 * d * g ^ 2 + -(a * c * e * g * h) + a ^ 2 * f * h ^ 2 = 0) {x : 𝕜}
    (h0 : g + h * x ≠ 0) : (g + h * x) * (d + e * x + f * x ^ 2) =
      (d * g * a⁻¹ + f * h * x * c⁻¹) * (a + b * x + c * x ^ 2) := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp [ha] at h1
    simp [h1] at h0
  have hh : h ≠ 0 := by
    rintro rfl
    simp [hc] at h1
    exact hg h1
  have key : a * c * ((g + h * x) * (d + e * x + f * x ^ 2)) =
      (d * g * c + f * h * x * a) * (a + b * x + c * x ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero hg hh)
    linear_combination (x * d * c * g + x ^ 2 * a * f * h) * h1 - (x * g + x ^ 2 * h) * h2
  field_simp
  linear_combination key

theorem section1_2_1_5_hasDerivAt_quadratic {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a b c t p : 𝕜} (h : P.powDefined (a + b * t + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (a + b * v + c * v ^ 2) p)
      (p * P.pow (a + b * t + c * t ^ 2) p * (b + c * (2 * t)) / (a + b * t + c * t ^ 2)) t := by
  refine K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) h ?_
  exact ((((hasDerivAt_id' t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv (by simp)

theorem section1_2_1_5_hasDerivAt_even {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a c t p : 𝕜} (h : P.powDefined (a + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (a + c * v ^ 2) p)
      (p * P.pow (a + c * t ^ 2) p * (c * (2 * t)) / (a + c * t ^ 2)) t := by
  refine K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) h ?_
  simpa using ((hasDerivAt_pow 2 t).const_mul c).const_add a

end

end OSR.Toolkit
