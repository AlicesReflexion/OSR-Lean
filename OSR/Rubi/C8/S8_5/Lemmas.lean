module

public import OSR.Rubi.C8.S8_5.Stated
public import OSR.Heads.SinhIntegral
public import OSR.Heads.CoshIntegral
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.5: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
integral function (`IntegralCalc`, in `OSR.Toolkit.IntegralFunctions`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi.S8_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem sinhIntegral_supported_real : Supported HeadSem.real [Heads.sinhIntegral] := by
  simp [Supported, Heads.sinhIntegral]

/-- `SinhIntegral` over ℝ. -/
theorem sinhIntegralCalc_real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.sinhIntegral]) :
    IntegralCalc (Interp.real.withExt E) ⟨"rubi1", "SinhIntegral"⟩ Heads.realSinhIntegral
      (Interp.real.fn .sinh) Set.univ := by
  have h := hE Heads.sinhIntegral (by simp) _ rfl
  simp only [Ext.Gives, Heads.sinhIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => iff_of_true ((h [z]).2.2 trivial) trivial,
    fun z _ => slope_mul Real.sinh_zero (Heads.hasDerivAt_realSinhIntegral z)⟩

theorem sinhIntegral_supported_complex : Supported HeadSem.complex [Heads.sinhIntegral] := by
  simp [Supported, Heads.sinhIntegral]

/-- `SinhIntegral` over ℂ. -/
theorem sinhIntegralCalc_complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.sinhIntegral]) :
    IntegralCalc (Interp.complex.withExt E) ⟨"rubi1", "SinhIntegral"⟩ Heads.complexSinhIntegral
      (Interp.complex.fn .sinh) Set.univ := by
  have h := hE Heads.sinhIntegral (by simp) _ rfl
  simp only [Ext.Gives, Heads.sinhIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => iff_of_true ((h [z]).2.2 trivial) trivial,
    fun z _ => slope_mul Complex.sinh_zero (Heads.hasDerivAt_complexSinhIntegral z)⟩


theorem coshIntegral_supported_real : Supported HeadSem.real [Heads.coshIntegral] := by
  simp [Supported, Heads.coshIntegral]

/-- `CoshIntegral` over ℝ. -/
theorem coshIntegralCalc_real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.coshIntegral]) :
    IntegralCalc (Interp.real.withExt E) ⟨"rubi1", "CoshIntegral"⟩ Heads.realCoshIntegral
      (Interp.real.fn .cosh) (Set.Ioi 0) := by
  have h := hE Heads.coshIntegral (by simp) _ rfl
  simp only [Ext.Gives, Heads.coshIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => quotient_mul (ne_of_gt hz) (Heads.hasDerivAt_realCoshIntegral hz)⟩

theorem coshIntegral_supported_complex : Supported HeadSem.complex [Heads.coshIntegral] := by
  simp [Supported, Heads.coshIntegral]

/-- `CoshIntegral` over ℂ. -/
theorem coshIntegralCalc_complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.coshIntegral]) :
    IntegralCalc (Interp.complex.withExt E) ⟨"rubi1", "CoshIntegral"⟩ Heads.complexCoshIntegral
      (Interp.complex.fn .cosh) Complex.slitPlane := by
  have h := hE Heads.coshIntegral (by simp) _ rfl
  simp only [Ext.Gives, Heads.coshIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => quotient_mul (Complex.slitPlane_ne_zero hz) (Heads.hasDerivAt_complexCoshIntegral hz)⟩


end

end OSR.Rubi.S8_5
