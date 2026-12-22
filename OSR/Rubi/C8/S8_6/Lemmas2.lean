module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.C8.S8_6.Lemmas
public import OSR.Heads.Gamma
public import OSR.Heads.PolyGamma
public import OSR.Toolkit.IncompleteGamma
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Rubi section 8.6: more lemmas (core v2 layout, docs/core-v2.md)

The derivative and the recurrence of `Γ(s, z)` with the powers of the statement, the derivative of
`Gamma`, and where `PolyGamma[n - 1, z]` is defined. -/

namespace OSR.Rubi.S8_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The derivative and the recurrence of `Γ(s, z)`, with the powers of `P`. -/
structure IncompleteGammaPow (I : Interp 𝕜) (P : PowerExt I) (Γ : 𝕜 → 𝕜 → 𝕜) (D : 𝕜 → Set 𝕜) :
    Prop where
  deriv : ∀ s, ∀ z ∈ D s, z ≠ 0 → P.powDefined z (s + -1) ∧
    HasDerivAt (Γ s) (-(P.pow z (s + -1) * I.exp (-z))) z
  /-- Unless `n = 1, 2, …`, `z` is off the cut. -/
  pos : ∀ n : 𝕜, ((∀ k : ℤ, ¬n = k) ∨ I.lt n 0 ∨ 0 = n) → ∀ z ∈ D n, ∀ p, P.powDefined z p ∧ z ∈ D p
  step : ∀ s, ∀ z ∈ D s, z ≠ 0 → Γ (s + 1) z = s * Γ s z + P.pow z s * I.exp (-z)

theorem IncompleteGammaPow.real (E : Ext ℝ) : IncompleteGammaPow (Interp.real.withExt E)
    (PowerExt.realWith E) realIncompleteGamma RealGammaDomain where
  deriv s z hz h0 := by
    refine ⟨?_, sub_eq_add_neg s 1 ▸ hasDerivAt_realIncompleteGamma hz⟩
    rcases hz with hz | ⟨n, rfl⟩
    · exact .inl hz
    · exact .inr ⟨h0, n, by push_cast; ring⟩
  pos n hn z hz p := by
    have h : 0 < z := hz.resolve_right fun ⟨k, hk⟩ => by
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      rcases hn with hn | hn | hn
      · exact hn (k + 1) (by rw [hk]; push_cast; rfl)
      · have h1 : n < 0 := hn
        linarith
      · linarith
    exact ⟨.inl h, .inl h⟩
  step _ _ hz _ := realIncompleteGamma_add_one hz

theorem IncompleteGammaPow.complex (E : Ext ℂ) : IncompleteGammaPow (Interp.complex.withExt E)
    (PowerExt.complexWith E) complexIncompleteGamma GammaDomain where
  deriv s z hz h0 := by
    refine ⟨?_, sub_eq_add_neg s 1 ▸ hasDerivAt_complexIncompleteGamma hz⟩
    rcases hz with hz | ⟨n, rfl⟩
    · exact .inl hz
    · exact .inr ⟨h0, n, by push_cast; ring⟩
  pos n hn z hz p := by
    have h : z ∈ Complex.slitPlane := hz.resolve_right fun ⟨k, hk⟩ => by
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      have h3 := congrArg Complex.re hk
      simp at h3
      rcases hn with hn | hn | hn
      · exact hn (k + 1) (by rw [hk]; push_cast; rfl)
      · have h1 : n.re < (0 : ℂ).re := hn.2.2
        simp at h1
        linarith
      · rw [← hn] at h3
        simp at h3
        linarith
    exact ⟨.inl h, .inl h⟩
  step _ _ hz _ := complexIncompleteGamma_add_one hz

/-- `I` reads the head `gamma` as `G`, with `G' = G ψ₀`, and `ψ (n - 1)` is defined where `ψ n`
is, for `n ≠ 0`. -/
structure GammaCalc (I : Interp 𝕜) (G : 𝕜 → 𝕜) (D : Set 𝕜) (ψ : 𝕜 → 𝕜 → 𝕜) : Prop where
  head : ∀ z, I.ext.head ⟨"hypergeo0", "gamma"⟩ [z] = G z
  dom : ∀ z, I.ext.headDefined ⟨"hypergeo0", "gamma"⟩ [z] ↔ z ∈ D
  deriv : ∀ z ∈ D, HasDerivAt G (G z * ψ 0 z) z

theorem hasDerivAt_complexGamma {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    HasDerivAt Complex.Gamma (Complex.Gamma z * complexPolyGamma 0 z) z := by
  refine (Complex.differentiableAt_Gamma z hz).hasDerivAt.congr_deriv ?_
  have h := complexPolyGamma_natCast 0 z
  rw [Nat.cast_zero, iteratedDeriv_zero] at h
  rw [h, Complex.digamma, logDeriv_apply, mul_div_cancel₀ _ (Complex.Gamma_ne_zero hz)]

theorem GammaCalc.real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.gamma]) :
    GammaCalc (Interp.real.withExt E) Real.Gamma {z | ∀ m : ℕ, z ≠ -m} realPolyGamma := by
  have h := hE Heads.gamma (by simp) _ rfl
  simp only [Ext.Gives, Heads.gamma] at h
  refine ⟨fun z => (h [z]).1, fun z => (h [z]).2, fun z hz => ?_⟩
  have h1 := (hasDerivAt_complexGamma (z := z)
    fun m hm => hz m (by exact_mod_cast hm)).real_of_complex
  simp only [Complex.Gamma_ofReal, Complex.ofReal_re, Complex.re_ofReal_mul] at h1
  simpa [realPolyGamma] using h1

theorem GammaCalc.complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.gamma]) :
    GammaCalc (Interp.complex.withExt E) Complex.Gamma {z | ∀ m : ℕ, z ≠ -m}
      complexPolyGamma := by
  have h := hE Heads.gamma (by simp) _ rfl
  simp only [Ext.Gives, Heads.gamma] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2, fun z hz => hasDerivAt_complexGamma hz⟩

theorem realPolyGammaDomain_sub_one (n : ℝ) (hn : n ≠ 0) (z : ℝ) (hz : z ∈ RealPolyGammaDomain n) :
    z ∈ RealPolyGammaDomain (n + -1) := by
  rcases hz with ⟨⟨k, rfl⟩, hz⟩ | ⟨⟨k, rfl⟩, hz⟩
  · cases k with
    | zero => simp at hn
    | succ k => exact .inl ⟨⟨k, by push_cast; ring⟩, hz⟩
  · exact .inr ⟨⟨k + 1, by push_cast; ring⟩, hz⟩

theorem polyGammaDomain_sub_one (n : ℂ) (hn : n ≠ 0) (z : ℂ) (hz : z ∈ PolyGammaDomain n) :
    z ∈ PolyGammaDomain (n + -1) := by
  rcases hz with ⟨⟨k, rfl⟩, hz⟩ | ⟨⟨k, rfl⟩, hz⟩
  · cases k with
    | zero => simp at hn
    | succ k => exact .inl ⟨⟨k, by push_cast; ring⟩, hz⟩
  · exact .inr ⟨⟨k + 1, by push_cast; ring⟩, hz⟩

end OSR.Rubi.S8_6
