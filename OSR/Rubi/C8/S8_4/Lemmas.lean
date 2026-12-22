module

public import OSR.Rubi.C8.S8_4.Stated
public import OSR.Heads.SinIntegral
public import OSR.Heads.CosIntegral
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.4: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
integral function (`IntegralCalc`, in `OSR.Toolkit.IntegralFunctions`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi.S8_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem sinIntegral_supported_real : Supported HeadSem.real [Heads.sinIntegral] := by
  simp [Supported, Heads.sinIntegral]

/-- `SinIntegral` over ℝ. -/
theorem sinIntegralCalc_real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.sinIntegral]) :
    IntegralCalc (Interp.real.withExt E) ⟨"rubi1", "SinIntegral"⟩ Heads.realSinIntegral
      Interp.real.sin Set.univ := by
  have h := hE Heads.sinIntegral (by simp) _ rfl
  simp only [Ext.Gives, Heads.sinIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => iff_of_true ((h [z]).2.2 trivial) trivial,
    fun z _ => slope_mul Real.sin_zero (Heads.hasDerivAt_realSinIntegral z)⟩

theorem sinIntegral_supported_complex : Supported HeadSem.complex [Heads.sinIntegral] := by
  simp [Supported, Heads.sinIntegral]

/-- `SinIntegral` over ℂ. -/
theorem sinIntegralCalc_complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.sinIntegral]) :
    IntegralCalc (Interp.complex.withExt E) ⟨"rubi1", "SinIntegral"⟩ Heads.complexSinIntegral
      Interp.complex.sin Set.univ := by
  have h := hE Heads.sinIntegral (by simp) _ rfl
  simp only [Ext.Gives, Heads.sinIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => iff_of_true ((h [z]).2.2 trivial) trivial,
    fun z _ => slope_mul Complex.sin_zero (Heads.hasDerivAt_complexSinIntegral z)⟩


theorem cosIntegral_supported_real : Supported HeadSem.real [Heads.cosIntegral] := by
  simp [Supported, Heads.cosIntegral]

/-- `CosIntegral` over ℝ. -/
theorem cosIntegralCalc_real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.cosIntegral]) :
    IntegralCalc (Interp.real.withExt E) ⟨"rubi1", "CosIntegral"⟩ Heads.realCosIntegral
      Interp.real.cos (Set.Ioi 0) := by
  have h := hE Heads.cosIntegral (by simp) _ rfl
  simp only [Ext.Gives, Heads.cosIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => quotient_mul (ne_of_gt hz) (Heads.hasDerivAt_realCosIntegral hz)⟩

theorem cosIntegral_supported_complex : Supported HeadSem.complex [Heads.cosIntegral] := by
  simp [Supported, Heads.cosIntegral]

/-- `CosIntegral` over ℂ. -/
theorem cosIntegralCalc_complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.cosIntegral]) :
    IntegralCalc (Interp.complex.withExt E) ⟨"rubi1", "CosIntegral"⟩ Heads.complexCosIntegral
      Interp.complex.cos Complex.slitPlane := by
  have h := hE Heads.cosIntegral (by simp) _ rfl
  simp only [Ext.Gives, Heads.cosIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => quotient_mul (Complex.slitPlane_ne_zero hz) (Heads.hasDerivAt_complexCosIntegral hz)⟩


end

end OSR.Rubi.S8_4
