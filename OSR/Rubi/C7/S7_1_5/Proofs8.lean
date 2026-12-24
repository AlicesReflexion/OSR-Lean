module

public import OSR.Rubi.C7.S7_1_5.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S7_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The rule only reorders the factors of the integrand. -/
theorem rule13_complexCoefficients_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule13_complexCoefficients.conditions
      rule13_complexCoefficients.body rule13_complexCoefficients.result
      rule13_complexCoefficients.integrals := by
  intro env hcs t hF
  simp [rule13_complexCoefficients, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, hi3, ho3, -, -, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) p = W2 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + c ^ 2 * d * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rule13_complexCoefficients_fractional_real : rule13_complexCoefficients.HoldsF .real :=
  rule13_complexCoefficients_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule13_complexCoefficients_fractional_complex : rule13_complexCoefficients.HoldsF .complex :=
  rule13_complexCoefficients_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    InvCalc.complex OrdCalc.complex

end OSR.Rubi.S7_1_5
