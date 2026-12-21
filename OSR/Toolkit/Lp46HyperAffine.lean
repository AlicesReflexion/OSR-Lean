module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.Lp46HyperAffine
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp46HyperAffine_iN _root_.OSR.Toolkit.lp46HyperAffine_i2 _root_.OSR.Toolkit.lp46HyperAffine_i1
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
set_option linter.unusedSimpArgs false

theorem powerDomain {f:ℝ → ℝ} {y:ℝ} (k:ℤ) (hc:Continuous f) (h:k<0 → f y ≠ 0) :
    ∀ᶠ u in 𝓝 y, k<0 → f u ≠ 0 := by
  by_cases hk:k<0
  · filter_upwards [hc.continuousAt.eventually_ne (h hk)] with u hu using fun _ => hu
  · exact Eventually.of_forall (fun _ z => False.elim (hk z))

end

end OSR.Toolkit
