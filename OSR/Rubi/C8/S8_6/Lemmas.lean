module

public import OSR.Rubi.C8.S8_6.Stated
public import OSR.Heads.IncompleteGamma
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.6: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
incomplete gamma function (`IncompleteGammaCalc`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi.S8_6

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `I` reads `Gamma[a, z]` as `Γ a z`, defined for `z` in `D a`.  In `step`, `g'` is the
derivative `-z^(a-1) e⁻ᶻ`, so `g' z` is the last term of `Γ(a+1, z) = a Γ(a, z) + z^a e⁻ᶻ`. -/
structure IncompleteGammaCalc (I : Interp 𝕜) (Γ : 𝕜 → 𝕜 → 𝕜) (D : 𝕜 → Set 𝕜) : Prop where
  head : ∀ a z, I.ext.head ⟨"rubi1", "Gamma"⟩ [a, z] = Γ a z
  dom : ∀ a z, I.ext.headDefined ⟨"rubi1", "Gamma"⟩ [a, z] ↔ z ∈ D a
  add_one : ∀ a, ∀ z ∈ D a, z ∈ D (a + 1)
  /-- `Γ(a-1, z)` is defined for every `z` if `a > 1` is an integer. -/
  sub_one : ∀ a, (∃ k, I.toInt? a = some k) → I.lt 1 a → ∀ z, z ∈ D (a + -1)
  step : ∀ a, ∀ z ∈ D a, ∃ g', HasDerivAt (Γ a) g' z ∧ Γ (a + 1) z = a * Γ a z - g' * z

theorem incompleteGamma_supported_real : Supported HeadSem.real [Heads.incompleteGamma] := by
  simp [Supported, Heads.incompleteGamma]

theorem incompleteGamma_supported_complex :
    Supported HeadSem.complex [Heads.incompleteGamma] := by
  simp [Supported, Heads.incompleteGamma]

theorem IncompleteGammaCalc.real {E : Ext ℝ}
    (hE : E.Admits HeadSem.real [Heads.incompleteGamma]) :
    IncompleteGammaCalc (Interp.real.withExt E) realIncompleteGamma RealGammaDomain := by
  have h := hE Heads.incompleteGamma (by simp) _ rfl
  simp only [Ext.Gives, Heads.incompleteGamma] at h
  refine ⟨fun a z => (h [a, z]).1, fun a z => (h [a, z]).2,
    fun a z hz => realGammaDomain_add_one hz, fun a hk ha z => ?_,
    fun a z hz => ⟨_, hasDerivAt_realIncompleteGamma hz, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hk
    have hk' : a = k := (intValue?_eq a k).1 hk
    have h0 : (1 : ℝ) < a := ha
    rw [hk'] at h0
    have h1 : 1 < k := by exact_mod_cast h0
    refine Or.inr ⟨(k - 2).toNat, ?_⟩
    have h2 : (((k - 2).toNat : ℤ) : ℝ) = ((k - 2 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h2
    rw [h2, ← hk']
    ring
  · have e : z ^ a = z ^ (a - 1) * z := by
      rcases hz with hz | ⟨n, rfl⟩
      · rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
      · rw [add_sub_cancel_right, Real.rpow_natCast, ← pow_succ]
        exact_mod_cast Real.rpow_natCast z (n + 1)
    rw [realIncompleteGamma_add_one hz, e]
    ring

theorem IncompleteGammaCalc.complex {E : Ext ℂ}
    (hE : E.Admits HeadSem.complex [Heads.incompleteGamma]) :
    IncompleteGammaCalc (Interp.complex.withExt E) complexIncompleteGamma GammaDomain := by
  have h := hE Heads.incompleteGamma (by simp) _ rfl
  simp only [Ext.Gives, Heads.incompleteGamma] at h
  refine ⟨fun a z => (h [a, z]).1, fun a z => (h [a, z]).2,
    fun a z hz => gammaDomain_add_one hz, fun a hk ha z => ?_,
    fun a z hz => ⟨_, hasDerivAt_complexIncompleteGamma hz, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hk
    have hk' : a = k := (intValue?_eq a k).1 hk
    have h0 : (1 : ℂ).re < a.re := ha.2.2
    rw [hk', Complex.one_re, Complex.intCast_re] at h0
    have h1 : 1 < k := by exact_mod_cast h0
    refine Or.inr ⟨(k - 2).toNat, ?_⟩
    have h2 : (((k - 2).toNat : ℤ) : ℂ) = ((k - 2 : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h2
    rw [h2, ← hk']
    ring
  · have e : z ^ a = z ^ (a - 1) * z := by
      rcases hz with hz | ⟨n, rfl⟩
      · conv_lhs => rw [← sub_add_cancel a 1, Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hz),
          Complex.cpow_one]
      · rw [add_sub_cancel_right, Complex.cpow_natCast, ← pow_succ]
        exact_mod_cast Complex.cpow_natCast z (n + 1)
    rw [complexIncompleteGamma_add_one hz, e]
    ring

end

end OSR.Rubi.S8_6
