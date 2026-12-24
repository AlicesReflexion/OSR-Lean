module

public import OSR.Toolkit.General
public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# The exponents m and m + 1/2

If v^m has a value and m is not an integer, then √v and v^(m + 1/2) have values too, and v^(m + 1/2) = v^m √v.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- `v ^ (m + 1/2) = v ^ m √v` for every exponent `m` that is not an integer. -/
def HalfShift {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I) : Prop :=
  ∀ v m : 𝕜, (¬∃ k : ℤ, m = k) → P.powDefined v m →
    I.rootDefined v 2 ∧ P.powDefined v (m + 1 * 2⁻¹) ∧ P.pow v (m + 1 * 2⁻¹) = P.pow v m * I.root v 2

theorem HalfShift.real : HalfShift Interp.real PowerExt.real := by
  intro v m hm h
  have hv : 0 < v := h.resolve_right fun h => hm h.2
  refine ⟨?_, .inl hv, ?_⟩
  · exact (real_rootDefined_two_iff v).2 hv.le
  · show v ^ (m + 1 * 2⁻¹) = v ^ m * Real.sqrt v
    rw [Real.rpow_add hv, Real.sqrt_eq_rpow]; norm_num

theorem HalfShift.complex : HalfShift Interp.complex PowerExt.complex := by
  intro v m hm h
  have hv : v ∈ Complex.slitPlane := h.resolve_right fun h => hm h.2
  have h2 := (Laws.complex).root_of_half v 2⁻¹ 1 (.inl hv) (by norm_num)
  refine ⟨h2, .inl hv, ?_⟩
  show v ^ (m + 1 * 2⁻¹) = v ^ m * v ^ ((2 : ℂ)⁻¹)
  rw [Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hv), one_mul]

end OSR.Toolkit
