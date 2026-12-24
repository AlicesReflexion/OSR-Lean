module

public import OSR.Rubi.C7.S7_2_4.Proofs4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.NoCommonDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: the rules with `₃F₂` have no real point

`arccosh (c x)` is real for `c x ≥ 1`, and `√(1 - c² x²)` in the results for `|c x| ≤ 1`. That leaves
`c x = 1`, where the integrand divides by zero.

For `c x > 1` there is an antiderivative in powers of `1/(c² x²)`, with `₂F₁(1/2, -m/2; 1 - m/2; 1/(c² x²))` and
`₃F₂(1, -m/2, (1 - m)/2; 1 - m/2, 1 - m/2; 1/(c² x²))`. This `₃F₂` is outside the domain on which `HypergeometricPFQ` is
defined here. -/

namespace OSR.Rubi.S7_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- No point has a real value of both sides. -/
theorem rule41_no_common_real_domain : rule41.NoCommonRealDomain rule41.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env hc v hF hO => ?_
  obtain ⟨w, hw, hG, -⟩ := hO
  have wc : w "c" = env "c" := by rw [hw "c" (by simp [rule41])]; simp [rule41]
  have wx : w "x" = v := by rw [hw "x" (by simp [rule41])]; simp [rule41]
  have hE := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [rule41, DefinedF, evalF, wc, wx, ↓definedF_neg_one] at hF hG
  simp only [CondF, DefinedF, evalF] at hE
  simp [Interp.real, Interp.withExt, intValue?_eq] at hF hG hE
  have h1 := hF.1.2
  have h2 := hG.1.1.1.2.1
  have h3 : env "c" * v = 1 := by nlinarith
  have h4 : env "d" + env "e" * v ^ 2 = 0 := by
    linear_combination v ^ 2 * hE - env "d" * (env "c" * v + 1) * h3
  exact hF.2.2 (by rw [h4, Real.sqrt_zero])

/-- No point has a real value of both sides. -/
theorem rule42_no_common_real_domain : rule42.NoCommonRealDomain rule42.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env hc v hF hO => ?_
  obtain ⟨w, hw, hG, -⟩ := hO
  have wc : w "c" = env "c" := by rw [hw "c" (by simp [rule42])]; simp [rule42]
  have wx : w "x" = v := by rw [hw "x" (by simp [rule42])]; simp [rule42]
  have hE := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [rule42, DefinedF, evalF, wc, wx, ↓definedF_neg_one] at hF hG
  simp only [CondF, DefinedF, evalF] at hE
  simp [Interp.real, Interp.withExt, intValue?_eq] at hF hG hE
  have h1 := hF.1.2
  have h2 := hG.1.1.1.2.1
  have h3 : env "c" * v = 1 := by nlinarith
  have h4 : env "d2" + env "e2" * v = 0 := by
    linear_combination v * hE - env "d2" * h3
  exact absurd hF.2 (by simp [h4])

end OSR.Rubi.S7_2_4
