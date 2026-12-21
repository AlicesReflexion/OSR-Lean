module

public import OSR.Calculus
public import OSR.Export
public import OSR.Interp
public import OSR.Toolkit.LocalSimp.Lp43ElementarySubst
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp43ElementarySubst_intZero _root_.OSR.Toolkit.lp43ElementarySubst_intOne _root_.OSR.Toolkit.lp43ElementarySubst_intM1
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- A positive integer with an integer reciprocal equals one. -/
theorem reciprocal_exponent {v : ℝ} {a b : ℤ} (ha : intValue? v = some a)
    (hb : intValue? v⁻¹ = some b) (pos : 0 < v⁻¹) : v=1 := by
  have ea := (intValue?_eq _ _).1 ha
  have eb := (intValue?_eq _ _).1 hb
  have nz : v ≠ 0 := ne_of_gt (inv_pos.mp pos)
  have one : a*b = 1 := by
    exact_mod_cast (show (a:ℝ)*(b:ℝ) = 1 by rw [←ea, ←eb, mul_inv_cancel₀ nz])
  have ap : 0 < a := by exact_mod_cast (show (0:ℝ)<a by rw [←ea];exact inv_pos.mp pos)
  have bp : 0 < b := by exact_mod_cast (show (0:ℝ)<b by rwa [←eb])
  have a1 : a = 1 := by nlinarith [Int.mul_nonneg (show 0≤a-1 by omega) (show 0≤b-1 by omega)]
  simpa [a1] using ea

end

end OSR.Toolkit
