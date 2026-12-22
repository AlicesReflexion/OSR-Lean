module

public import OSR.Calculus
public import OSR.Export
public import OSR.FractionalPower.InverseFunctions
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_4

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem phase {a b c d t : ℝ} (hb : b ≠ 0) (h1 : b*c + -(a*d) = 0)
    (h2 : d*b⁻¹ = 2) : c+d*t=2*(a+b*t) := by
  field_simp [hb] at h2
  have hc : c = 2*a := by
    apply mul_left_cancel₀ hb
    linear_combination h1 + a*h2
  rw [hc]
  linear_combination t*h2

end

end OSR.Rubi.S4_7_4
