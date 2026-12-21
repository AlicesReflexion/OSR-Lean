module

public import OSR.Calculus
public import OSR.Export
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem scale {K : Type} [Field K] (a d t : K) (n : ℤ)
    (ht : t ≠ 0) (hn : (n : K) ≠ 0) (hd : d ≠ 0) :
    (n : K)⁻¹ * ((a * (t^n * d)⁻¹) * ((n : K) * t^(n-1))) =
      a * (t * d)⁻¹ := by
  rw [zpow_sub₀ ht, zpow_one]
  have hpow := zpow_ne_zero n ht
  field_simp

end

end OSR.Toolkit
