module

public import OSR.Calculus
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.Lp50HyperEmpty
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp50HyperEmpty_iN2 _root_.OSR.Toolkit.lp50HyperEmpty_iN1 _root_.OSR.Toolkit.lp50HyperEmpty_i2 _root_.OSR.Toolkit.lp50HyperEmpty_i1 _root_.OSR.Toolkit.lp50HyperEmpty_i0
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem cotDegenerate (c d e z : ℝ) (g:c^2*d^2+e^2=0) (den:d+e*z≠0) (hc:c≠0) : False := by
  have sq : (c*d)^2+e^2=0 := by rwa [mul_pow]
  have ez : e=0 := by nlinarith [sq_nonneg (c*d),sq_nonneg e]
  have cd : c*d=0 := by nlinarith [sq_nonneg (c*d)]
  exact den (by simp [(mul_eq_zero.mp cd).resolve_left hc,ez])

theorem separateCharts {w : ℝ} (nz:w≠0) (lo:-1<w) (hi:w<1)
    (loi:-1<w⁻¹) (hii:w⁻¹<1) : False := by
  rcases lt_or_gt_of_ne nz with h | h
  · have h' : (-w)⁻¹<1 := by rw [inv_neg];linarith
    have := (inv_lt_one₀ (neg_pos.mpr h)).1 h'
    linarith
  · have := (inv_lt_one₀ h).1 hii
    linarith

end

end OSR.Toolkit
