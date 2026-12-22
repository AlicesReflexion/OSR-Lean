module

public import OSR.Rubi.C8.S8_3.Stated
public import OSR.Heads.ExpIntegralE
public import OSR.Heads.LogIntegral
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
integral function (`IntegralCalc`, in `OSR.Toolkit.IntegralFunctions`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi.S8_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem expIntegralEi_supported_real : Supported HeadSem.real [Heads.expIntegralEi] := by
  simp [Supported, Heads.expIntegralEi]

/-- `ExpIntegralEi` over ℝ. -/
theorem expIntegralEiCalc_real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.expIntegralEi]) :
    IntegralCalc (Interp.real.withExt E) ⟨"rubi1", "ExpIntegralEi"⟩ Heads.realExpIntegralEi
      Interp.real.exp {x | x ≠ 0} := by
  have h := hE Heads.expIntegralEi (by simp) _ rfl
  simp only [Ext.Gives, Heads.expIntegralEi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => quotient_mul hz (Heads.hasDerivAt_realExpIntegralEi hz)⟩

theorem expIntegralEi_supported_complex : Supported HeadSem.complex [Heads.expIntegralEi] := by
  simp [Supported, Heads.expIntegralEi]

/-- `ExpIntegralEi` over ℂ. -/
theorem expIntegralEiCalc_complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.expIntegralEi]) :
    IntegralCalc (Interp.complex.withExt E) ⟨"rubi1", "ExpIntegralEi"⟩ Heads.complexExpIntegralEi
      Interp.complex.exp Complex.slitPlane := by
  have h := hE Heads.expIntegralEi (by simp) _ rfl
  simp only [Ext.Gives, Heads.expIntegralEi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => quotient_mul (Complex.slitPlane_ne_zero hz) (Heads.hasDerivAt_complexExpIntegralEi hz)⟩


/-- `I` reads `ExpIntegralE[n, z]` as `E n z`, defined for `z` in `D n`. -/
structure ExpIntegralECalc (I : Interp 𝕜) (E : 𝕜 → 𝕜 → 𝕜) (D : 𝕜 → Set 𝕜) : Prop where
  head : ∀ n z, I.ext.head ⟨"rubi1", "ExpIntegralE"⟩ [n, z] = E n z
  dom : ∀ n z, I.ext.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ D n
  ne_zero : ∀ n, ∀ z ∈ D n, z ≠ 0
  sub_one : ∀ n, ∀ z ∈ D n, z ∈ D (n + -1)
  /-- `E_(n+1)` is defined where `E_n` is, if `n` is a negative integer. -/
  add_one : ∀ m n, m + n = 0 → (∃ k, I.toInt? m = some k) → I.lt 0 m → ∀ z ∈ D n, z ∈ D (n + 1)
  deriv : ∀ n, ∀ z ∈ D n, HasDerivAt (E n) (-E (n + -1) z) z

theorem expIntegralE_supported_real : Supported HeadSem.real [Heads.expIntegralE] := by
  simp [Supported, Heads.expIntegralE]

theorem expIntegralE_supported_complex : Supported HeadSem.complex [Heads.expIntegralE] := by
  simp [Supported, Heads.expIntegralE]

theorem ExpIntegralECalc.real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.expIntegralE]) :
    ExpIntegralECalc (Interp.real.withExt E) Heads.realExpIntegralE
      Heads.RealExpIntegralEDomain := by
  have h := hE Heads.expIntegralE (by simp) _ rfl
  simp only [Ext.Gives, Heads.expIntegralE] at h
  refine ⟨fun n z => (h [n, z]).1, fun n z => (h [n, z]).2,
    fun n z hz => Heads.realExpIntegralEDomain_ne_zero hz, fun n z hz => ?_, fun m n hmn hk hm z hz => ?_,
    fun n z hz => ?_⟩
  · simpa [sub_eq_add_neg] using Heads.realExpIntegralEDomain_sub_one hz
  · obtain ⟨k, hk⟩ := hk
    have hk' : m = k := (intValue?_eq m k).1 hk
    have h0 : (0 : ℝ) < m := hm
    rw [hk'] at h0
    have h1 : 0 < k := by exact_mod_cast h0
    refine Or.inr ⟨Heads.realExpIntegralEDomain_ne_zero hz, (k - 1).toNat, ?_⟩
    have h2 : (((k - 1).toNat : ℤ) : ℝ) = ((k - 1 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h2
    rw [h2, ← hk']
    linarith
  · simpa [sub_eq_add_neg] using Heads.hasDerivAt_realExpIntegralE hz

theorem ExpIntegralECalc.complex {E : Ext ℂ}
    (hE : E.Admits HeadSem.complex [Heads.expIntegralE]) :
    ExpIntegralECalc (Interp.complex.withExt E) Heads.complexExpIntegralE
      Heads.ExpIntegralEDomain := by
  have h := hE Heads.expIntegralE (by simp) _ rfl
  simp only [Ext.Gives, Heads.expIntegralE] at h
  refine ⟨fun n z => (h [n, z]).1, fun n z => (h [n, z]).2,
    fun n z hz => Heads.expIntegralEDomain_ne_zero hz, fun n z hz => ?_, fun m n hmn hk hm z hz => ?_,
    fun n z hz => ?_⟩
  · simpa [sub_eq_add_neg] using Heads.expIntegralEDomain_sub_one hz
  · obtain ⟨k, hk⟩ := hk
    have hk' : m = k := (intValue?_eq m k).1 hk
    have h0 : (0 : ℂ).re < m.re := hm.2.2
    rw [hk', Complex.zero_re, Complex.intCast_re] at h0
    have h1 : 0 < k := by exact_mod_cast h0
    refine Or.inr ⟨Heads.expIntegralEDomain_ne_zero hz, (k - 1).toNat, ?_⟩
    have h2 : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h2
    rw [h2, ← hk']
    linear_combination hmn
  · simpa [sub_eq_add_neg] using Heads.hasDerivAt_complexExpIntegralE hz

end

end OSR.Rubi.S8_3
