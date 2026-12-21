module

public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted

/-- Reciprocal integer powers cancel before any principal-power branch issue arises. -/
theorem quotient_law {K : Type*} [Field K] (a b y z : K) (m n : ℤ)
    (hy : y≠0) (sum : m+n=0) (defined : n<0 → a+b*(z/y)≠0) :
    (n<0 → a*y+b*z≠0) ∧ (y⁻¹)^m*(a+b*(z/y))^n=(a*y+b*z)^n := by
  have term : a*y+b*z=(a+b*(z/y))*y := by field_simp
  have inn : m = -n := by omega
  rw [term,inn,mul_zpow,zpow_neg,inv_zpow,inv_inv,mul_comm ((a+b*(z/y))^n)]
  exact ⟨fun h => mul_ne_zero (defined h) hy,rfl⟩

theorem indices (m n : ℝ) (i j : ℤ) (hm : intValue? m=some i) (hn : intValue? n=some j)
    (e : m+n=0) : i+j=0 := by
  rw [(intValue?_eq ..).1 hm,(intValue?_eq ..).1 hn] at e
  exact_mod_cast e

end

end OSR.Toolkit
