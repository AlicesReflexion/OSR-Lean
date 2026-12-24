module

public import OSR.Rubi.C8.S8_6.Lemmas
public import OSR.Rubi.C8.S8_6.Stated2
public import OSR.Heads.LogGamma
public import OSR.Heads.PolyGamma
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Rubi.C8.S8_6.Stated

@[expose] public section
noncomputable section

/-! # Rubi section 8.6: proofs (core v2 layout, docs/core-v2.md)

The rules for `Gamma[n, a + b x]`, `LogGamma`, and `PolyGamma` with a linear argument. -/

namespace OSR.Rubi.S8_6

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Γ ψ : 𝕜 → 𝕜 → 𝕜} {Dₐ : 𝕜 → Set 𝕜}

/-- `I` reads `PolyGamma[n, z]` as `ψ n z`, defined for `z` in `D n`. -/
structure PolyGammaCalc (I : Interp 𝕜) (ψ : 𝕜 → 𝕜 → 𝕜) (D : 𝕜 → Set 𝕜) : Prop where
  head : ∀ n z, I.ext.head ⟨"rubi1", "PolyGamma"⟩ [n, z] = ψ n z
  dom : ∀ n z, I.ext.headDefined ⟨"rubi1", "PolyGamma"⟩ [n, z] ↔ z ∈ D n
  add_one : ∀ n, ∀ z ∈ D n, z ∈ D (n + 1)
  deriv : ∀ n, ∀ z ∈ D n, HasDerivAt (ψ n) (ψ (n + 1) z) z

/-- `I` reads `LogGamma[z]` as `ψ (-1) z`, defined where `PolyGamma[-2, z]` is. -/
structure LogGammaCalc (I : Interp 𝕜) (ψ : 𝕜 → 𝕜 → 𝕜) (D : 𝕜 → Set 𝕜) : Prop where
  head : ∀ z, I.ext.head ⟨"rubi1", "LogGamma"⟩ [z] = ψ (-1) z
  dom : ∀ z, I.ext.headDefined ⟨"rubi1", "LogGamma"⟩ [z] ↔ z ∈ D (-2)

theorem PolyGammaCalc.real {hs : List HeadSem} (hs' : Heads.polyGamma ∈ hs) {E : Ext ℝ}
    (hE : E.Admits HeadSem.real hs) :
    PolyGammaCalc (Interp.real.withExt E) realPolyGamma RealPolyGammaDomain := by
  have h := hE Heads.polyGamma hs' _ rfl
  simp only [Ext.Gives, Heads.polyGamma] at h
  refine ⟨fun n z => (h [n, z]).1, fun n z => (h [n, z]).2, fun n z hz => ?_,
    fun n z hz => hasDerivAt_realPolyGamma hz⟩
  rcases hz with ⟨⟨k, rfl⟩, hz⟩ | ⟨⟨k, rfl⟩, hz⟩
  · exact .inl ⟨⟨k + 1, by push_cast; rfl⟩, hz⟩
  · cases k with
    | zero => exact .inl ⟨⟨0, by simp⟩, fun m hm => by
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        linarith⟩
    | succ k => exact .inr ⟨⟨k, by push_cast; ring⟩, hz⟩

theorem PolyGammaCalc.complex {hs : List HeadSem} (hs' : Heads.polyGamma ∈ hs) {E : Ext ℂ}
    (hE : E.Admits HeadSem.complex hs) :
    PolyGammaCalc (Interp.complex.withExt E) complexPolyGamma PolyGammaDomain := by
  have h := hE Heads.polyGamma hs' _ rfl
  simp only [Ext.Gives, Heads.polyGamma] at h
  exact ⟨fun n z => (h [n, z]).1, fun n z => (h [n, z]).2, fun n z hz => polyGammaDomain_add_one hz,
    fun n z hz => hasDerivAt_complexPolyGamma hz⟩

theorem LogGammaCalc.real {hs : List HeadSem} (hs' : Heads.logGamma ∈ hs) {E : Ext ℝ}
    (hE : E.Admits HeadSem.real hs) :
    LogGammaCalc (Interp.real.withExt E) realPolyGamma RealPolyGammaDomain := by
  have h := hE Heads.logGamma hs' _ rfl
  simp only [Ext.Gives, Heads.logGamma] at h
  refine ⟨fun z => (h [z]).1, fun z => (h [z]).2.trans ⟨fun hz => .inr ⟨⟨1, by norm_num⟩, hz⟩, ?_⟩⟩
  rintro (⟨⟨k, hk⟩, -⟩ | ⟨-, hz⟩)
  · have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  · exact hz

theorem LogGammaCalc.complex {hs : List HeadSem} (hs' : Heads.logGamma ∈ hs) {E : Ext ℂ}
    (hE : E.Admits HeadSem.complex hs) :
    LogGammaCalc (Interp.complex.withExt E) complexPolyGamma PolyGammaDomain := by
  have h := hE Heads.logGamma hs' _ rfl
  simp only [Ext.Gives, Heads.logGamma] at h
  refine ⟨fun z => (h [z]).1, fun z => (h [z]).2.trans ⟨fun hz => .inr ⟨⟨1, by norm_num⟩, hz⟩, ?_⟩⟩
  rintro (⟨⟨k, hk⟩, -⟩ | ⟨-, hz⟩)
  · have h1 := congrArg Complex.re hk
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    simp at h1
    linarith
  · exact hz

theorem incompleteGamma_deriv_real (a z : ℝ) (hz : z ∈ RealGammaDomain a) :
    ∃ g', HasDerivAt (realIncompleteGamma a) g' z ∧ HasDerivAt (realIncompleteGamma (a + 1)) (g' * z) z := by
  refine ⟨_, hasDerivAt_realIncompleteGamma hz, (hasDerivAt_realIncompleteGamma (realGammaDomain_add_one hz)).congr_deriv ?_⟩
  have e : z ^ a = z ^ (a - 1) * z := by
    rcases hz with hz | ⟨n, rfl⟩
    · rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
    · rw [add_sub_cancel_right, Real.rpow_natCast, ← pow_succ]
      exact_mod_cast Real.rpow_natCast z (n + 1)
  rw [add_sub_cancel_right, e]
  ring

theorem incompleteGamma_deriv_complex (a z : ℂ) (hz : z ∈ GammaDomain a) :
    ∃ g', HasDerivAt (complexIncompleteGamma a) g' z ∧ HasDerivAt (complexIncompleteGamma (a + 1)) (g' * z) z := by
  refine ⟨_, hasDerivAt_complexIncompleteGamma hz, (hasDerivAt_complexIncompleteGamma (gammaDomain_add_one hz)).congr_deriv ?_⟩
  have e : z ^ a = z ^ (a - 1) * z := by
    rcases hz with hz | ⟨n, rfl⟩
    · conv_lhs => rw [← sub_add_cancel a 1, Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hz),
          Complex.cpow_one]
    · rw [add_sub_cancel_right, Complex.cpow_natCast, ← pow_succ]
      exact_mod_cast Complex.cpow_natCast z (n + 1)
  rw [add_sub_cancel_right, e]
  ring

theorem rule1_holdsF (K : PowerCalc I P) (gc : IncompleteGammaCalc I Γ Dₐ)
    (hd : ∀ a, ∀ z ∈ Dₐ a, ∃ g', HasDerivAt (Γ a) g' z ∧ HasDerivAt (Γ (a + 1)) (g' * z) z) :
    AntiderivHoldsUnderF I P "x" rule1.conditions rule1.body rule1.result := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b at *
  have hD1 : ∀ᶠ v in 𝓝 t, a + b * v ∈ Dₐ (n + 1) := hF.mono fun v => gc.add_one n _
  refine ⟨by tauto, ?_⟩
  obtain ⟨g', hg, hg1⟩ := hd _ _ hF.self_of_nhds
  have hl := hasDerivAt_add_mul a b t
  have H := ((hl.fun_mul (hg.comp t hl)).mul_const b⁻¹).fun_add ((hg1.comp t hl).const_mul (-1 * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [Function.comp]; ring)
  simp only [Function.comp]
  field_simp
  ring

theorem rule12_holdsF (K : PowerCalc I P) (pc : PolyGammaCalc I ψ Dₐ) (lg : LogGammaCalc I ψ Dₐ) :
    AntiderivHoldsUnderF I P "x" rule12.conditions rule12.body rule12.result := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pc.head, pc.dom, lg.head, lg.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  refine ⟨by tauto, ?_⟩
  have H := ((pc.deriv _ _ hF.self_of_nhds).comp t (hasDerivAt_add_mul a b t)).mul_const b⁻¹
  refine H.congr_deriv ?_
  rw [show (-2 : 𝕜) + 1 = -1 by norm_num]
  field_simp

theorem rule13_holdsF (K : PowerCalc I P) (pc : PolyGammaCalc I ψ Dₐ) (lg : LogGammaCalc I ψ Dₐ) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body
      rule13.result rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pc.head, pc.dom, lg.head,
    lg.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD : ∀ᶠ v in 𝓝 t, a + b * v ∈ Dₐ (-2) := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  obtain ⟨-, hP⟩ := power_down K hp.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := (pc.deriv _ _ hD.self_of_nhds).comp t (hasDerivAt_add_mul a b t)
  rw [show (-2 : 𝕜) + 1 = -1 by norm_num] at hG
  have H := ((hP.fun_mul hG).mul_const b⁻¹).fun_add (hΦ.const_mul (-d * m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [Function.comp]; ring)
  simp only [Function.comp]
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rule17_holdsF (K : PowerCalc I P) (pc : PolyGammaCalc I ψ Dₐ)
    (h1 : ∀ m, I.lt m (-1) → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body
      rule17.result rule17.integrals := by
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pc.head, pc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hm := h1 m (by tauto)
  have hD : ∀ᶠ v in 𝓝 t, a + b * v ∈ Dₐ n := by tauto
  have hD1 : ∀ᶠ v in 𝓝 t, a + b * v ∈ Dₐ (n + 1) := hD.mono fun v => pc.add_one n _
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  obtain ⟨-, hP⟩ := power_up K hp.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := (pc.deriv _ _ hD.self_of_nhds).comp t (hasDerivAt_add_mul a b t)
  have H := ((hP.fun_mul hG).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add
    (hΦ.const_mul (-b * ((m + 1)⁻¹ * d⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [Function.comp]; ring)
  simp only [Function.comp]
  have hd : d ≠ 0 := by tauto
  field_simp
  ring

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨incompleteGamma_supported_real, fun E hE => rule1_holdsF (PowerCalc.realWith E) (IncompleteGammaCalc.real hE)
    incompleteGamma_deriv_real⟩

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads, Heads.logGamma, Heads.polyGamma], fun E hE =>
    rule12_holdsF (PowerCalc.realWith E) (.real (by simp [rule12.heads]) hE) (.real (by simp [rule12.heads]) hE)⟩

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads, Heads.logGamma, Heads.polyGamma], fun E hE =>
    rule13_holdsF (PowerCalc.realWith E) (.real (by simp [rule13.heads]) hE) (.real (by simp [rule13.heads]) hE)⟩

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads, Heads.polyGamma], fun E hE =>
    rule17_holdsF (PowerCalc.realWith E) (.real (by simp [rule17.heads]) hE) (fun _ => lt_neg_one_add_one_ne_real)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨incompleteGamma_supported_complex, fun E hE => rule1_holdsF (PowerCalc.complexWith E) (IncompleteGammaCalc.complex hE)
    incompleteGamma_deriv_complex⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads, Heads.logGamma, Heads.polyGamma], fun E hE =>
    rule12_holdsF (PowerCalc.complexWith E) (.complex (by simp [rule12.heads]) hE) (.complex (by simp [rule12.heads]) hE)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads, Heads.logGamma, Heads.polyGamma], fun E hE =>
    rule13_holdsF (PowerCalc.complexWith E) (.complex (by simp [rule13.heads]) hE) (.complex (by simp [rule13.heads]) hE)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads, Heads.polyGamma], fun E hE =>
    rule17_holdsF (PowerCalc.complexWith E) (.complex (by simp [rule17.heads]) hE) (fun _ => lt_neg_one_add_one_ne_complex)⟩

end

end OSR.Rubi.S8_6
