module

public import OSR.Rubi.C4.S4_1_10.Stated4
public import OSR.Rubi.C8.S8_5.Lemmas
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md)

`sin (i z) = i sinh z`, with `SinhIntegral`. -/

namespace OSR.Rubi.S4_1_10

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Shi : 𝕜 → 𝕜} {DS : Set 𝕜} {ι : 𝕜}

/-- RUBI 4.1.10 #3, in any interpretation with these laws. -/
theorem rule3_holdsF [CharZero 𝕜] (K : PowerCalc I P) (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid :
    I.ext.headDefined ⟨"nums1", "i"⟩ []) (shi : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn
    .sinh) DS) (hDS : ∀ z, z ∈ DS) (hsin : ∀ z, I.sin (ι * z) = ι * I.fn .sinh z) :
    AntiderivHoldsUnderF I P "x" rule3.conditions rule3.body rule3.result := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hi, hid, shi.head, shi.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "fz" = fz, env "c" = c, env "d" = d at *
  obtain ⟨hde, hf, hd⟩ := hcs
  have hu : c + d * t ≠ 0 := K.ne_of_closed_neg_one hF.self_of_nhds
  refine ⟨⟨⟨.inl hd, .of_forall fun x => hDS _⟩, .inl hd⟩, ?_⟩
  obtain ⟨G', hG, hG'⟩ := shi.affine_mul (hDS (c * f * fz * d⁻¹ + f * fz * t))
  refine ((hG.const_mul ι).mul_const d⁻¹).congr_deriv ?_
  have e1 : e + f * (fz * ι) * t = ι * (c * f * fz * d⁻¹ + f * fz * t) := by
    field_simp
    linear_combination hde
  have e2 : c * f * fz * d⁻¹ + f * fz * t = f * fz * (c + d * t) * d⁻¹ := by field_simp
  rw [e1, hsin, ← hG', e2]
  field_simp

/-- RUBI 4.1.10 #3, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.imaginaryUnit, Heads.sinhIntegral],
    fun E hE => rule3_holdsF (PowerCalc.complexWith E)
      (imaginaryUnit_complex (by simp [rule3.heads]) hE).1 (imaginaryUnit_complex (by simp
          [rule3.heads]) hE).2 (S8_5.sinhIntegralCalc_complex (hE.single (by simp [rule3.heads])))
      (fun _ => Set.mem_univ _)
      (fun z => by
        change Complex.sin (Complex.I * z) = Complex.I * Complex.sinh z
        rw [mul_comm, Complex.sin_mul_I, mul_comm])⟩

end

end OSR.Rubi.S4_1_10
