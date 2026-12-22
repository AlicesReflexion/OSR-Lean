module

public import OSR.FractionalPower.WithExt
public import OSR.Heads.LogIntegral

@[expose] public section

/-! # Lemmas for the rules with `LogIntegral`

`LogIntegralCalc` collects what the proofs use, so that one proof serves ℝ and ℂ. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `I` reads the head `LogIntegral` as `G`, defined on `D`, with the derivative `1 / log z`. -/
structure LogIntegralCalc (I : Interp 𝕜) (G : 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  head : ∀ z, I.ext.head ⟨"rubi1", "LogIntegral"⟩ [z] = G z
  dom : ∀ z, I.ext.headDefined ⟨"rubi1", "LogIntegral"⟩ [z] ↔ z ∈ D
  ln : ∀ z ∈ D, I.lnDefined z ∧ I.ln z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z ∧ z ≠ 0
  deriv : ∀ z ∈ D, HasDerivAt G (I.ln z)⁻¹ z

theorem logIntegral_supported_real : Supported HeadSem.real [Heads.logIntegral] := by
  simp [Supported, Heads.logIntegral]

theorem logIntegral_supported_complex : Supported HeadSem.complex [Heads.logIntegral] := by
  simp [Supported, Heads.logIntegral]

theorem LogIntegralCalc.real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.logIntegral]) :
    LogIntegralCalc (Interp.real.withExt E) Heads.realLogIntegral {x | 0 < x ∧ x ≠ 1} := by
  have h := hE Heads.logIntegral (by simp) _ rfl
  simp only [Ext.Gives, Heads.logIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => ⟨hz.1, Real.log_ne_zero_of_pos_of_ne_one hz.1 hz.2, Real.hasDerivAt_log hz.1.ne',
      hz.1.ne'⟩,
    fun z hz => Heads.hasDerivAt_realLogIntegral hz.1 hz.2⟩

theorem LogIntegralCalc.complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.logIntegral]) :
    LogIntegralCalc (Interp.complex.withExt E) Heads.complexLogIntegral
      {z | z ∈ Complex.slitPlane ∧ Complex.log z ∈ Complex.slitPlane} := by
  have h := hE Heads.logIntegral (by simp) _ rfl
  simp only [Ext.Gives, Heads.logIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => ⟨Complex.slitPlane_ne_zero hz.1, Complex.slitPlane_ne_zero hz.2,
      Complex.hasDerivAt_log hz.1, Complex.slitPlane_ne_zero hz.1⟩,
    fun z hz => Heads.hasDerivAt_complexLogIntegral hz.1 hz.2⟩

end OSR.Toolkit
