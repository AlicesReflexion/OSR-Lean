module

public import OSR.Rubi.C3.S3_3.Stated3
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.ElementaryDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md)

The substitution `u = d + e x` in an integrand with `PolyLog`. -/

namespace OSR.Rubi.S3_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 3.3 #48, in any interpretation with these laws. -/
theorem rule58_holdsF [CharZero 𝕜] (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis) :
    AntiderivSubstHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals
        rule58.substs := by
  intro env hcs t hF
  simp [rule58, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    pl.head, pl.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "k" = k, env "h" = h, env "i" = i, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "e" = e, env "n" = n, env "p" = p, env "f" = f, env "g" = g at *
  casesm* _ ∧ _
  have he : e ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hg : g ≠ 0 := ‹_›
  have hf : f ≠ 0 := ‹_›
  have hx : ∀ x, h + i * x = h * (d + e * x) * d⁻¹ := fun x => by
    field_simp
    refine mul_left_cancel₀ hf ?_
    linear_combination -d * x * ‹g * h + -(f * i) = 0› - h * x * ‹e * f + -(d * g) = 0›
  have hy : f + g * t = g * (d + e * t) * e⁻¹ := by
    field_simp
    linear_combination ‹e * f + -(d * g) = 0›
  have h1 : ∀ᶠ x in 𝓝 (d + e * t), h * x * d⁻¹ ∈ DLis := by
    refine nhds_affine he (Q := fun u => h * u * d⁻¹ ∈ DLis) ?_
    simpa only [hx] using ‹∀ᶠ x in 𝓝 t, h + i * x ∈ DLis›
  have h2 := nhds_affine he (Q := fun u => P.powDefined u n) ‹_›
  have h3 := nhds_affine he (Q := fun u => I.lnDefined (c * P.pow u n)) ‹_›
  have h4 := nhds_affine he (Q := fun u => P.powDefined (a + b * I.ln (c * P.pow u n)) p) ‹_›
  have hu := K.ne_zero _ _ h2.self_of_nhds
  have h5 : ∀ᶠ x in 𝓝 (d + e * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    h2.mono fun x h => .inl (K.ne_zero _ _ h)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t (hasDerivAt_add_mul d e t)).const_mul g⁻¹).congr_deriv ?_
  rw [hx, hy]
  field_simp

/-- RUBI 3.3 #48, over ℝ. -/
theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads, Heads.polyLog],
    fun E hE => rule58_holdsF (PowerCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule58.heads])))⟩

/-- RUBI 3.3 #48, over ℂ. -/
theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads, Heads.polyLog],
    fun E hE => rule58_holdsF (PowerCalc.complexWith E)
      (PolyLogCalc.complex (hE.single (by simp [rule58.heads])))⟩

end

end OSR.Rubi.S3_3
