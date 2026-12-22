module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Toolkit.IncompleteGamma
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Rubi section 8.3: more lemmas (core v2 layout, docs/core-v2.md)

The recurrence of `ExpIntegralE[n, z]` in `n`, and where its neighbours are defined. -/

namespace OSR.Rubi.S8_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- Where `ExpIntegralE[n + 1, z]` is defined, and its recurrence. -/
structure ExpIntegralEStep (I : Interp 𝕜) (E : 𝕜 → 𝕜 → 𝕜) (D : 𝕜 → Set 𝕜) : Prop where
  succ : ∀ n, n ≠ 0 → ∀ z ∈ D n, z ∈ D (n + 1)
  /-- Unless `n = 0, -1, -2, …`, `z` is off the cut. -/
  pos : ∀ n, (I.lt 0 n ∨ ∀ k : ℤ, ¬n = k) → ∀ z ∈ D n, ∀ s, z ∈ D s
  step : ∀ z, (∀ s, z ∈ D s) → ∀ s, z * E s z = I.exp (-z) - s * E (s + 1) z

theorem ExpIntegralEStep.real (E : Ext ℝ) : ExpIntegralEStep (Interp.real.withExt E)
    Heads.realExpIntegralE Heads.RealExpIntegralEDomain where
  succ n hn z hz := by
    rcases hz with hz | ⟨h0, k, rfl⟩
    · exact .inl hz
    · cases k with
      | zero => simp at hn
      | succ k => exact .inr ⟨h0, k, by push_cast; ring⟩
  pos n hn z hz s := by
    refine .inl (hz.resolve_right ?_)
    rintro ⟨-, k, rfl⟩
    rcases hn with hn | hn
    · have h1 : (0 : ℝ) < -k := hn
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    · exact hn (-k) (by push_cast; rfl)
  step z hz s := by
    have h0 : 0 < z := (hz (1 / 2)).resolve_right fun ⟨_, k, hk⟩ => by
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    have h1 := realIncompleteGamma_add_one (a := -s) (x := z) (.inl h0)
    rw [Heads.realExpIntegralE, Heads.realExpIntegralE, show 1 - s = -s + 1 by ring, h1,
      show 1 - (s + 1) = -s by ring, add_sub_cancel_right, Real.rpow_sub_one h0.ne',
      Real.rpow_neg h0.le]
    have h3 := (Real.rpow_pos_of_pos h0 s).ne'
    change _ = Real.exp (-z) - _
    field_simp
    ring

theorem ExpIntegralEStep.complex (E : Ext ℂ) : ExpIntegralEStep (Interp.complex.withExt E)
    Heads.complexExpIntegralE Heads.ExpIntegralEDomain where
  succ n hn z hz := by
    rcases hz with hz | ⟨h0, k, rfl⟩
    · exact .inl hz
    · cases k with
      | zero => simp at hn
      | succ k => exact .inr ⟨h0, k, by push_cast; ring⟩
  pos n hn z hz s := by
    refine .inl (hz.resolve_right ?_)
    rintro ⟨-, k, rfl⟩
    rcases hn with hn | hn
    · have h1 : (0 : ℂ).re < (-(k : ℂ)).re := hn.2.2
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      simp at h1
      linarith
    · exact hn (-k) (by push_cast; rfl)
  step z hz s := by
    have h0 : z ∈ Complex.slitPlane := (hz (1 / 2)).resolve_right fun ⟨_, k, hk⟩ => by
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      have h3 := congrArg Complex.re hk
      norm_num at h3
      linarith
    have hz0 := Complex.slitPlane_ne_zero h0
    have h1 := complexIncompleteGamma_add_one (a := -s) (z := z) (.inl h0)
    rw [Heads.complexExpIntegralE, Heads.complexExpIntegralE, show 1 - s = -s + 1 by ring, h1,
      show 1 - (s + 1) = -s by ring, add_sub_cancel_right, Complex.cpow_sub _ _ hz0,
      Complex.cpow_neg, Complex.cpow_one]
    have h3 : z ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hz0]
    change _ = Complex.exp (-z) - _
    field_simp
    ring

/-- `2 ln z` is in the domain of `ExpIntegralEi` where `LogIntegral[z]` is defined. -/
theorem two_ln_real (E : Ext ℝ) : ∀ z ∈ {x : ℝ | 0 < x ∧ x ≠ 1},
    2 * (Interp.real.withExt E).ln z ∈ {x : ℝ | x ≠ 0} ∧
      (Interp.real.withExt E).exp (2 * (Interp.real.withExt E).ln z) = z ^ 2 := by
  rintro z ⟨h0, h1⟩
  refine ⟨mul_ne_zero two_ne_zero (Real.log_ne_zero_of_pos_of_ne_one h0 h1), ?_⟩
  change Real.exp (2 * Real.log z) = z ^ 2
  rw [two_mul, Real.exp_add, Real.exp_log h0, sq]

theorem two_ln_complex (E : Ext ℂ) :
    ∀ z ∈ {z : ℂ | z ∈ Complex.slitPlane ∧ Complex.log z ∈ Complex.slitPlane},
      2 * (Interp.complex.withExt E).ln z ∈ Complex.slitPlane ∧
        (Interp.complex.withExt E).exp (2 * (Interp.complex.withExt E).ln z) = z ^ 2 := by
  rintro z ⟨h0, h1⟩
  refine ⟨?_, ?_⟩
  · change 2 * Complex.log z ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff] at h1 ⊢
    simpa using h1
  · change Complex.exp (2 * Complex.log z) = z ^ 2
    rw [two_mul, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero h0), sq]

end OSR.Rubi.S8_3
