module

public import OSR.Rubi.C3.S3_2_2.Proofs5
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: the factor in the logarithm of `rule16` does not change with `x` -/

namespace OSR.Rubi.S3_2_2
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The factor in the integral that remains does not change near a point off the cut. -/
theorem rule16_factor_eventually_const (E : Ext ℂ) (env : String → ℂ) (t : ℂ) (h0 : env "n" + env "mn" = 0)
    (h : ∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env "x" v) rule16.body)
    (hC : ∀ e ∈ rule16.offCutComplex, evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env "x" t) e ∈ Complex.slitPlane) :
    ∀ᶠ s in 𝓝 t, (env "u0" + env "u1" * s) ^ env "n" * ((env "v0" + env "v1" * s) ^ env "n" *
        ((env "u0" + env "u1" * s) * (env "v0" + env "v1" * s)⁻¹) ^ env "n")⁻¹ =
      (env "u0" + env "u1" * t) ^ env "n" * ((env "v0" + env "v1" * t) ^ env "n" *
        ((env "u0" + env "u1" * t) * (env "v0" + env "v1" * t)⁻¹) ^ env "n")⁻¹ := by
  have hC := hC _ List.mem_cons_self
  simp only [evalF, Int.cast_neg, Int.cast_one, (Laws.complexWith E).pow.pow_neg_one] at hC
  have hp := h.mono fun v hv => rule16_powers _ _ _ hv
  simp only [String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    PowerExt.complexWith] at hp hC
  by_cases hn : ∃ k : ℤ, env "n" = k
  · obtain ⟨k, hk⟩ := hn
    have one : ∀ᶠ s in 𝓝 t, (env "u0" + env "u1" * s) ^ env "n" * ((env "v0" + env "v1" * s) ^ env "n" *
        ((env "u0" + env "u1" * s) * (env "v0" + env "v1" * s)⁻¹) ^ env "n")⁻¹ = 1 := hp.mono fun s hs => by
      have a : env "u0" + env "u1" * s ≠ 0 := hs.1.elim Complex.slitPlane_ne_zero (·.1)
      have b : env "v0" + env "v1" * s ≠ 0 := hs.2.elim Complex.slitPlane_ne_zero (·.1)
      rw [hk, Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow, inv_zpow]
      have a := zpow_ne_zero k a
      have b := zpow_ne_zero k b
      generalize (env "u0" + env "u1" * s) ^ k = p at *
      generalize (env "v0" + env "v1" * s) ^ k = q at *
      rw [mul_comm p q⁻¹, mul_inv_cancel_left₀ b, mul_inv_cancel₀ a]
    exact one.mono fun s hs => hs.trans one.self_of_nhds.symm
  · obtain ⟨h1, h2⟩ := hp.self_of_nhds
    exact quotient_factor_eventually_const (u := fun s => env "u0" + env "u1" * s)
      (v := fun s => env "v0" + env "v1" * s) _ (by fun_prop) (by fun_prop)
      (h1.resolve_right fun h => hn h.2) (h2.resolve_right fun ⟨_, k, hk⟩ => hn ⟨-k, by
        push_cast; linear_combination h0 - hk⟩) hC
end OSR.Rubi.S3_2_2
