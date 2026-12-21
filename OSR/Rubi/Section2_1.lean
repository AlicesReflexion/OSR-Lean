module

public import OSR.FractionalPower.Functions
public import OSR.IntegrationNum1.Exponential

@[expose] public section

/-! # RUBI 2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p

Proofs under `fractional_powers/1` of the strengthened variants of 2.1 #9 and #10 (Rubi
4.16.1 numbers; release #10 and #12), whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section2_1

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem rubi21r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi21r9Nondeg.conditions
      IntegrationNum1.rubi21r9Nondeg.body IntegrationNum1.rubi21r9Nondeg.result
      IntegrationNum1.rubi21r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi21r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨-, -, ⟨⟨ha, hd⟩, hm1⟩, -⟩ := hcs
  obtain ⟨hC, ⟨hE1, hE2⟩, hU⟩ := hF
  refine ⟨⟨⟨hC, hE1, hE2⟩, ⟨hE1, hE2⟩, hU⟩, fun Φ hΦ => ⟨⟨⟨hC.mono fun x hx =>
    K.defined_add_one hx, Or.inl ⟨⟨ha, hd⟩, hm1⟩⟩, Or.inl ha⟩, ?_⟩⟩
  have hU0 := K.ne_of_closed_neg_one hU.self_of_nhds
  simp only [K.pow_neg_one] at hΦ ⊢
  generalize P.pow (P.pow F (g * (e + f * t))) n = G at hU0 hΦ ⊢
  have hC0 := hC.self_of_nhds
  have hc0 : c + d * t ≠ 0 := K.ne_zero _ _ hC0
  have hP := K.hasDerivAt_affine1 (K.defined_add_one hC0)
  refine ((hP.mul_const _).add ((hΦ.const_mul (b * a⁻¹)).neg)).congr_deriv ?_
  rw [show m + 1 - 1 = m by ring]
  field_simp
  ring

private theorem rubi21r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi21r10Nondeg.conditions
      IntegrationNum1.rubi21r10Nondeg.body IntegrationNum1.rubi21r10Nondeg.result
      IntegrationNum1.rubi21r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi21r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, -, -, ha⟩ := hcs
  obtain ⟨hC, ⟨hE1, hE2⟩, hU⟩ := hF
  refine ⟨⟨⟨hC, ⟨hE1, hE2⟩, hU.mono fun x hx => K.defined_add_one hx⟩, ⟨hC, hE1, hE2⟩, ⟨hE1, hE2⟩,
    hU⟩, fun Φ h1 h2 => ⟨Or.inl ha, ?_⟩⟩
  have hU0 := K.ne_zero _ _ hU.self_of_nhds
  rw [K.pow_add_one _ hU0] at h1
  simp only [K.pow_neg_one]
  generalize P.pow (P.pow F (g * (e + f * t))) n = G at hU0 h1 h2 ⊢
  refine ((h1.const_mul a⁻¹).add ((h2.const_mul (b * a⁻¹)).neg)).congr_deriv ?_
  field_simp
  ring

theorem rubi21r9Nondeg_holdsF_real : IntegrationNum1.rubi21r9Nondeg.HoldsF .real :=
  rubi21r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi21r9Nondeg_holdsF_complex : IntegrationNum1.rubi21r9Nondeg.HoldsF .complex :=
  rubi21r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

theorem rubi21r10Nondeg_holdsF_real : IntegrationNum1.rubi21r10Nondeg.HoldsF .real :=
  rubi21r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi21r10Nondeg_holdsF_complex : IntegrationNum1.rubi21r10Nondeg.HoldsF .complex :=
  rubi21r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end OSR.Rubi.Section2_1
