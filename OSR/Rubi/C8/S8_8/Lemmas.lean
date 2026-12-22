module

public import OSR.FractionalPower.WithExt
public import OSR.Heads.PolyLog
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Rubi section 8.8: lemmas (core v2 layout, docs/core-v2.md)

`ln (1 - z)` where `PolyLog[2, z]` is defined. -/

namespace OSR.Rubi.S8_8

open OSR OSR.Calculus OSR.FractionalPower

theorem ln_one_sub_real (E : Ext ℝ) : ∀ z ∈ {x : ℝ | x < 1},
    (Interp.real.withExt E).lnDefined (1 - z) ∧
      HasDerivAt (Interp.real.withExt E).ln (1 - z)⁻¹ (1 - z) := fun z hz => by
  have h : 0 < 1 - z := sub_pos.2 hz
  exact ⟨h, Real.hasDerivAt_log h.ne'⟩

theorem ln_one_sub_complex (E : Ext ℂ) : ∀ z ∈ Heads.polyLogPlane,
    (Interp.complex.withExt E).lnDefined (1 - z) ∧
      HasDerivAt (Interp.complex.withExt E).ln (1 - z)⁻¹ (1 - z) := fun z hz => by
  have h : 1 - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases hz with hz | hz
    · exact .inr (by simpa using hz)
    · exact .inl (by simpa using hz)
  exact ⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩

end OSR.Rubi.S8_8
