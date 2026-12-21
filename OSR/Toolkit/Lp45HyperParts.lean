module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Toolkit.LocalSimp.Lp45HyperParts
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp45HyperParts_iN _root_.OSR.Toolkit.lp45HyperParts_i2
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp45HyperParts_monomial {c t : ℝ} (n : ℤ) (dn : n<0 → t≠0) :
    HasDerivAt (fun z => c*z^n) (c*((n:ℝ)*t^(n-1))) t :=
  (hasDerivAt_zpow n t (by by_cases ne:t=0; exact Or.inr (by by_contra! h; exact dn h ne); exact Or.inl ne)).const_mul c

theorem lp45HyperParts_positive_power {f : ℝ → ℝ} {D t : ℝ} (a b : ℝ) (p : ℤ) (hp : 0 < p)
    (df : HasDerivAt f D t) :
    HasDerivAt (fun w => (a+b*f w)^p) (((p:ℝ)*(a+b*f t)^(p-1))*(b*D)) t :=
  (hasDerivAt_zpow p _ (Or.inr (by omega))).comp t ((df.const_mul b).const_add a)

theorem weighted_slope (t : ℝ) (m n : ℤ)
    (dm : m < 0 → t ≠ 0) (dn : n < 0 → t ≠ 0) :
    t^(m+1)*((n:ℝ)*t^(n-1)) = (n:ℝ)*t^(m+n) := by
  by_cases z : t=0
  · subst t
    by_cases nn : n=0
    · simp [nn]
    · have h₁ : m+1 ≠ 0 := by by_contra h; exact dm (by omega) rfl
      have h₂ : m+n ≠ 0 := by by_contra h; by_cases q:m<0;exact dm q rfl;exact dn (by omega) rfl
      simp [zero_zpow _ h₁,zero_zpow _ h₂]
  · rw [show t^(m+n)=t^(m+1)*t^(n-1) by rw [← zpow_add₀ z];congr 1;ring]
    ring

end

end OSR.Toolkit
