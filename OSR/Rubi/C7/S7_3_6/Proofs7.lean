module

public import OSR.Rubi.C7.S7_3_6.Proofs2
public import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs for every exponent -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule44_fractional_real : rule44.HoldsF .real := by
  refine Laws.real.linear (by decide) fun env hc x hF => ?_
  simp [rule44, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed] at hc hF ⊢
  obtain ⟨h1, h2, hp, -, h3, -, h4, -, -, -, h5⟩ := hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  obtain ⟨hQ, hz⟩ := hF
  have hz : -1 < a + b * x ∧ a + b * x < 1 := hz
  have hD : 1 + -a ^ 2 ≠ 0 := fun h => mul_ne_zero (pow_ne_zero 2 h5) h3 (by rw [h] at h2; linarith)
  have hp : (∃ k : ℤ, p = k) ∨ 0 < c * (1 + -a ^ 2)⁻¹ := hp.imp_right fun h => h.2
  have hκ := mul_ne_zero h3 (inv_ne_zero hD)
  have p₁ : 0 < 1 + -a + -(b * x) := by linarith [hz.2]
  have p₂ : 0 < 1 + a + b * x := by linarith [hz.1]
  have hd : d * (1 + -a ^ 2) = -(2 * a * b * c) := by
    apply mul_left_cancel₀ h5
    linear_combination (1 + -a ^ 2) * h1 + 2 * a * h2
  have e1 : c + d * x + e * x ^ 2 =
      c * (1 + -a ^ 2)⁻¹ * ((1 + -a + -(b * x)) * (1 + a + b * x)) := by
    field_simp
    linear_combination x * hd + x ^ 2 * h2
  have e2 : Interp.real.exp (n * Interp.real.fn .arctanh (a + b * x)) =
      (1 + a + b * x) ^ (n * 2⁻¹) * ((1 + -a + -(b * x)) ^ (n * 2⁻¹))⁻¹ := by
    refine (RealRule.exp_artanh hz.1 hz.2 n).trans ?_
    rw [show 1 + (a + b * x) = 1 + a + b * x by
        ring, show 1 - (a + b * x) = 1 + -a + -(b * x) by ring]
  refine ⟨⟨.inl p₁, .inl p₂⟩, ⟨hD, RealRule.defined_of hp hκ⟩, ?_⟩
  simp only [RealRule.pow_eq] at *
  rw [e2, e1, RealRule.mul_base hp (mul_pos p₁ p₂), Real.mul_rpow p₁.le p₂.le,
    Real.rpow_add p₁, Real.rpow_neg p₁.le, Real.rpow_add p₂]
  ring

end OSR.Rubi.S7_3_6
