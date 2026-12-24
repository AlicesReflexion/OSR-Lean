module

public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: `sinh(e (a + b x)/(c + d x))^n` with the substitution `y = 1/(c + d x)`, for all `n` -/

namespace OSR.Rubi.S6_7_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule51_reciprocal (L : Laws I P) : AntiderivSubstHoldsF I P "x" rule51.conditions
    rule51.body rule51.result rule51.integrals rule51.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ?_
  simp [rule51, CondF, DefinedF, evalF, substEnvF, substAtF, L.pow.pow_neg_one, L.pow.pow_ofNat, L.sinh_defined,
    L.cosh_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨h1, h2⟩ := hF
  have H0 : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0 := h1.mono fun v hv => hv.elim id (L.pow.ne_zero _ _)
  have arg : ∀ v, c + d * v ≠ 0 →
      b * e * d⁻¹ + -(e * (b * c + -(a * d)) * (c + d * v)⁻¹ * d⁻¹) = e * (a + b * v) * (c + d * v)⁻¹ := by
    intro v hv
    field_simp
    ring
  have t0 := H0.self_of_nhds
  refine ⟨h1, -d⁻¹, -d * ((c + d * t) ^ 2)⁻¹, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ((hasStrictDerivAt_inv t0).comp t (hasStrictDerivAt_affine c d t)).congr_deriv (by ring)
  · simp [hcs, t0]
  · refine ⟨.inl hcs, ?_⟩
    filter_upwards [H0, h2] with v hv h
    rwa [arg v hv]
  · filter_upwards [H0] with v hv
    exact .inl hv
  · rw [arg t t0]
    generalize P.pow (I.fn .sinh (e * (a + b * t) * (c + d * t)⁻¹)) n = Z
    field_simp
  · intro Φ v
    exact ⟨.inl hcs, by ring⟩

theorem rule51_fractional_real : rule51.HoldsF .real := rule51_reciprocal .real

theorem rule51_fractional_complex : rule51.HoldsF .complex := rule51_reciprocal .complex

theorem rule52_reciprocal (L : Laws I P) : AntiderivSubstHoldsF I P "x" rule52.conditions
    rule52.body rule52.result rule52.integrals rule52.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ?_
  simp [rule52, CondF, DefinedF, evalF, substEnvF, substAtF, L.pow.pow_neg_one, L.pow.pow_ofNat, L.sinh_defined,
    L.cosh_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨h1, h2⟩ := hF
  have H0 : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0 := h1.mono fun v hv => hv.elim id (L.pow.ne_zero _ _)
  have arg : ∀ v, c + d * v ≠ 0 →
      b * e * d⁻¹ + -(e * (b * c + -(a * d)) * (c + d * v)⁻¹ * d⁻¹) = e * (a + b * v) * (c + d * v)⁻¹ := by
    intro v hv
    field_simp
    ring
  have t0 := H0.self_of_nhds
  refine ⟨h1, -d⁻¹, -d * ((c + d * t) ^ 2)⁻¹, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ((hasStrictDerivAt_inv t0).comp t (hasStrictDerivAt_affine c d t)).congr_deriv (by ring)
  · simp [hcs, t0]
  · refine ⟨.inl hcs, ?_⟩
    filter_upwards [H0, h2] with v hv h
    rwa [arg v hv]
  · filter_upwards [H0] with v hv
    exact .inl hv
  · rw [arg t t0]
    generalize P.pow (I.fn .cosh (e * (a + b * t) * (c + d * t)⁻¹)) n = Z
    field_simp
  · intro Φ v
    exact ⟨.inl hcs, by ring⟩

theorem rule52_fractional_real : rule52.HoldsF .real := rule52_reciprocal .real

theorem rule52_fractional_complex : rule52.HoldsF .complex := rule52_reciprocal .complex

end

end OSR.Rubi.S6_7_9
