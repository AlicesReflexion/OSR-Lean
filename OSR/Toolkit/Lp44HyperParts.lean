module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Toolkit.LocalSimp.Lp44HyperParts
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp44HyperParts_iN _root_.OSR.Toolkit.lp44HyperParts_i2
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp44HyperParts_monomial {c t : ℝ} (n : ℤ) (dn : n<0 → t≠0) :
    HasDerivAt (fun z => c*z^n) (c*((n:ℝ)*t^(n-1))) t :=
  (hasDerivAt_zpow n t (by by_cases ne:t=0; exact Or.inr (by by_contra! h; exact dn h ne); exact Or.inl ne)).const_mul c

theorem lp44HyperParts_positive_power {f : ℝ → ℝ} {D t : ℝ} (a b : ℝ) (p : ℤ) (hp : 0 < p)
    (df : HasDerivAt f D t) :
    HasDerivAt (fun w => (a+b*f w)^p) (((p:ℝ)*(a+b*f t)^(p-1))*(b*D)) t :=
  (hasDerivAt_zpow p _ (Or.inr (by omega))).comp t ((df.const_mul b).const_add a)

end

end OSR.Toolkit
