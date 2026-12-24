module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Powers of a positive multiple -/

namespace OSR.Toolkit

open OSR OSR.FractionalPower

/-- Over ℂ, a power of `u` has a value where the same power of `d u` with `d > 0` has one. -/
theorem powDefined_of_scaled_complex {E : Ext ℂ} {d u p : ℂ} (hd : (Interp.complex.withExt E).lt 0 d)
    (h : (PowerExt.complexWith E).powDefined (d * u) p) : (PowerExt.complexWith E).powDefined u p := by
  have h2 : 0 < d.re := hd.2.2
  have h3 : d = (d.re : ℂ) := Complex.ext rfl (by have h : d.im = 0 := hd.2.1; simpa using h)
  rcases h with h | ⟨h0, h⟩
  · refine .inl ?_
    rw [h3] at h
    rcases h with h | h
    · exact .inl ((mul_pos_iff_of_pos_left h2).1 (by simpa using h))
    · exact .inr (right_ne_zero_of_mul (a := d.re) (by simpa using h))
  · exact .inr ⟨right_ne_zero_of_mul h0, h⟩

end OSR.Toolkit
