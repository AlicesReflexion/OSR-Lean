module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Rubi.C8.S8_1.Stated
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.HypergeometricIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md)

`Erf`, `Erfc`, and `Erfi` of `d (a + b ln (c x^n))` over ℝ, and products of `Erf`, `Erfc`, or `Erfi` with
the sine, the cosine (over ℂ), the hyperbolic sine, and the hyperbolic cosine of `c + d x^2`. -/

namespace OSR.Rubi.S8_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 8.1 #49, in any interpretation with these laws. -/
theorem rule49_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (L : LogCalc I) (S : SignCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivRecHoldsF I P "x" rule49.conditions rule49.body rule49.result rule49.integrals := by
  intro env hcs t hF
  simp [rule49, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hE.comp hu
  have ht := hasDerivAt_id' t
  refine ⟨⟨hn, hl⟩, fun Φ H1 => ⟨⟨hn, hl⟩, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.1 #49, over ℝ. -/
theorem rule49_v2fractional_real : CRule.HoldsFX rule49.heads rule49 .real :=
  ⟨by simp [Supported, rule49.heads, Heads.erf], fun E hE => rule49_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (LogCalc.realWith E) (SignCalc.real E)
    (IsErf.real (by simp [rule49.heads]) hE)⟩

/-- RUBI 8.1 #50, in any interpretation with these laws. -/
theorem rule50_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (L : LogCalc I) (S : SignCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivRecHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals := by
  intro env hcs t hF
  simp [rule50, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hEc.comp hu
  have ht := hasDerivAt_id' t
  refine ⟨⟨hn, hl⟩, fun Φ H1 => ⟨⟨hn, hl⟩, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.1 #50, over ℝ. -/
theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads, Heads.erfc], fun E hE => rule50_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (LogCalc.realWith E) (SignCalc.real E)
    (IsErfc.real (by simp [rule50.heads]) hE)⟩

/-- RUBI 8.1 #51, in any interpretation with these laws. -/
theorem rule51_holdsF (K : PowerCalc I P)
    (L : LogCalc I) (S : SignCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  intro env hcs t hF
  simp [rule51, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hEi.comp hu
  have ht := hasDerivAt_id' t
  refine ⟨⟨hn, hl⟩, fun Φ H1 => ⟨⟨hn, hl⟩, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.1 #51, over ℝ. -/
theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads, Heads.erfi], fun E hE => rule51_holdsF (PowerCalc.realWith E) (LogCalc.realWith E) (SignCalc.real E)
    (IsErfi.real (by simp [rule51.heads]) hE)⟩

/-- RUBI 8.1 #53, in any interpretation with these laws. -/
theorem rule53_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (L : LogCalc I) (S : SignCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivRecHoldsF I P "x" rule53.conditions rule53.body rule53.result rule53.integrals := by
  intro env hcs t hF
  simp [rule53, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hE.comp hu
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m := ‹_›
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hq (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_scale1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 := K.pow_add_one m (K.ne_zero _ _ hq.self_of_nhds)
  refine ⟨⟨hq, hn, hl⟩, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1]
  field_simp
  ring

/-- RUBI 8.1 #53, over ℝ. -/
theorem rule53_v2fractional_real : CRule.HoldsFX rule53.heads rule53 .real :=
  ⟨by simp [Supported, rule53.heads, Heads.erf], fun E hE => rule53_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (LogCalc.realWith E) (SignCalc.real E)
    (IsErf.real (by simp [rule53.heads]) hE)⟩

/-- RUBI 8.1 #54, in any interpretation with these laws. -/
theorem rule54_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (L : LogCalc I) (S : SignCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  intro env hcs t hF
  simp [rule54, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hEc.comp hu
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m := ‹_›
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hq (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_scale1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 := K.pow_add_one m (K.ne_zero _ _ hq.self_of_nhds)
  refine ⟨⟨hq, hn, hl⟩, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1]
  field_simp
  ring

/-- RUBI 8.1 #54, over ℝ. -/
theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads, Heads.erfc], fun E hE => rule54_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (LogCalc.realWith E) (SignCalc.real E)
    (IsErfc.real (by simp [rule54.heads]) hE)⟩

/-- RUBI 8.1 #55, in any interpretation with these laws. -/
theorem rule55_holdsF (K : PowerCalc I P)
    (L : LogCalc I) (S : SignCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivRecHoldsF I P "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  intro env hcs t hF
  simp [rule55, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne]
    at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hu := (((ln_pow_deriv K L hn.self_of_nhds hl.self_of_nhds).const_mul b).const_add a).const_mul d
  have hg := hEi.comp hu
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m := ‹_›
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hq (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_scale1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 := K.pow_add_one m (K.ne_zero _ _ hq.self_of_nhds)
  refine ⟨⟨hq, hn, hl⟩, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1]
  field_simp
  ring

/-- RUBI 8.1 #55, over ℝ. -/
theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads, Heads.erfi], fun E hE => rule55_holdsF (PowerCalc.realWith E) (LogCalc.realWith E) (SignCalc.real E)
    (IsErfi.real (by simp [rule55.heads]) hE)⟩

/-- RUBI 8.1 #56, in any interpretation with these laws. -/
theorem rule56_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hE : IsErf I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hsin : ∀ u, I.sin u = ι * 2⁻¹ * (I.exp (-(ι * u)) - I.exp (ι * u))) :
    AntiderivRecHoldsF I P "x" rule56.conditions rule56.body rule56.result rule56.integrals := by
  intro env hcs t hF
  simp [rule56, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hsin, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #56, over ℂ. -/
theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex :=
  ⟨by simp [Supported, rule56.heads, Heads.imaginaryUnit, Heads.erf], fun E hE => rule56_holdsF (PowerCalc.complexWith E)
    (IsErf.complex (by simp [rule56.heads]) hE) (imaginaryUnit_complex (by simp [rule56.heads]) hE).1 (imaginaryUnit_complex (by simp [rule56.heads]) hE).2 complex_sin_exp⟩

/-- RUBI 8.1 #57, in any interpretation with these laws. -/
theorem rule57_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hsin : ∀ u, I.sin u = ι * 2⁻¹ * (I.exp (-(ι * u)) - I.exp (ι * u))) :
    AntiderivRecHoldsF I P "x" rule57.conditions rule57.body rule57.result rule57.integrals := by
  intro env hcs t hF
  simp [rule57, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hsin, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #57, over ℂ. -/
theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads, Heads.imaginaryUnit, Heads.erfc], fun E hE => rule57_holdsF (PowerCalc.complexWith E)
    (IsErfc.complex (by simp [rule57.heads]) hE) (imaginaryUnit_complex (by simp [rule57.heads]) hE).1 (imaginaryUnit_complex (by simp [rule57.heads]) hE).2 complex_sin_exp⟩

/-- RUBI 8.1 #58, in any interpretation with these laws. -/
theorem rule58_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hsin : ∀ u, I.sin u = ι * 2⁻¹ * (I.exp (-(ι * u)) - I.exp (ι * u))) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals := by
  intro env hcs t hF
  simp [rule58, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hsin, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #58, over ℂ. -/
theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads, Heads.imaginaryUnit, Heads.erfi], fun E hE => rule58_holdsF (PowerCalc.complexWith E)
    (IsErfi.complex (by simp [rule58.heads]) hE) (imaginaryUnit_complex (by simp [rule58.heads]) hE).1 (imaginaryUnit_complex (by simp [rule58.heads]) hE).2 complex_sin_exp⟩

/-- RUBI 8.1 #59, in any interpretation with these laws. -/
theorem rule59_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hE : IsErf I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcos : ∀ u, I.cos u = 2⁻¹ * (I.exp (-(ι * u)) + I.exp (ι * u))) :
    AntiderivRecHoldsF I P "x" rule59.conditions rule59.body rule59.result rule59.integrals := by
  intro env hcs t hF
  simp [rule59, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hcos, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #59, over ℂ. -/
theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex :=
  ⟨by simp [Supported, rule59.heads, Heads.imaginaryUnit, Heads.erf], fun E hE => rule59_holdsF (PowerCalc.complexWith E)
    (IsErf.complex (by simp [rule59.heads]) hE) (imaginaryUnit_complex (by simp [rule59.heads]) hE).1 (imaginaryUnit_complex (by simp [rule59.heads]) hE).2 complex_cos_exp⟩

/-- RUBI 8.1 #60, in any interpretation with these laws. -/
theorem rule60_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcos : ∀ u, I.cos u = 2⁻¹ * (I.exp (-(ι * u)) + I.exp (ι * u))) :
    AntiderivRecHoldsF I P "x" rule60.conditions rule60.body rule60.result rule60.integrals := by
  intro env hcs t hF
  simp [rule60, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hcos, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #60, over ℂ. -/
theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex :=
  ⟨by simp [Supported, rule60.heads, Heads.imaginaryUnit, Heads.erfc], fun E hE => rule60_holdsF (PowerCalc.complexWith E)
    (IsErfc.complex (by simp [rule60.heads]) hE) (imaginaryUnit_complex (by simp [rule60.heads]) hE).1 (imaginaryUnit_complex (by simp [rule60.heads]) hE).2 complex_cos_exp⟩

/-- RUBI 8.1 #61, in any interpretation with these laws. -/
theorem rule61_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcos : ∀ u, I.cos u = 2⁻¹ * (I.exp (-(ι * u)) + I.exp (ι * u))) :
    AntiderivRecHoldsF I P "x" rule61.conditions rule61.body rule61.result rule61.integrals := by
  intro env hcs t hF
  simp [rule61, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hcos, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

/-- RUBI 8.1 #61, over ℂ. -/
theorem rule61_v2fractional_complex : CRule.HoldsFX rule61.heads rule61 .complex :=
  ⟨by simp [Supported, rule61.heads, Heads.imaginaryUnit, Heads.erfi], fun E hE => rule61_holdsF (PowerCalc.complexWith E)
    (IsErfi.complex (by simp [rule61.heads]) hE) (imaginaryUnit_complex (by simp [rule61.heads]) hE).1 (imaginaryUnit_complex (by simp [rule61.heads]) hE).2 complex_cos_exp⟩

/-- RUBI 8.1 #62, in any interpretation with these laws. -/
theorem rule62_holdsF (K : PowerCalc I P) (C : FunCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivRecHoldsF I P "x" rule62.conditions rule62.body rule62.result rule62.integrals := by
  intro env hcs t hF
  simp [rule62, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.sinh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #62, over ℝ. -/
theorem rule62_v2fractional_real : CRule.HoldsFX rule62.heads rule62 .real :=
  ⟨by simp [Supported, rule62.heads, Heads.erf], fun E hE => rule62_holdsF (PowerCalc.realWith E) (FunCalc.realWith E)
    (IsErf.real (by simp [rule62.heads]) hE)⟩

/-- RUBI 8.1 #62, over ℂ. -/
theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex :=
  ⟨by simp [Supported, rule62.heads, Heads.erf], fun E hE => rule62_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E)
    (IsErf.complex (by simp [rule62.heads]) hE)⟩

/-- RUBI 8.1 #63, in any interpretation with these laws. -/
theorem rule63_holdsF (K : PowerCalc I P) (C : FunCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivRecHoldsF I P "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  intro env hcs t hF
  simp [rule63, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.sinh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #63, over ℝ. -/
theorem rule63_v2fractional_real : CRule.HoldsFX rule63.heads rule63 .real :=
  ⟨by simp [Supported, rule63.heads, Heads.erfc], fun E hE => rule63_holdsF (PowerCalc.realWith E) (FunCalc.realWith E)
    (IsErfc.real (by simp [rule63.heads]) hE)⟩

/-- RUBI 8.1 #63, over ℂ. -/
theorem rule63_v2fractional_complex : CRule.HoldsFX rule63.heads rule63 .complex :=
  ⟨by simp [Supported, rule63.heads, Heads.erfc], fun E hE => rule63_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E)
    (IsErfc.complex (by simp [rule63.heads]) hE)⟩

/-- RUBI 8.1 #64, in any interpretation with these laws. -/
theorem rule64_holdsF (K : PowerCalc I P) (C : FunCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivRecHoldsF I P "x" rule64.conditions rule64.body rule64.result rule64.integrals := by
  intro env hcs t hF
  simp [rule64, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.sinh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #64, over ℝ. -/
theorem rule64_v2fractional_real : CRule.HoldsFX rule64.heads rule64 .real :=
  ⟨by simp [Supported, rule64.heads, Heads.erfi], fun E hE => rule64_holdsF (PowerCalc.realWith E) (FunCalc.realWith E)
    (IsErfi.real (by simp [rule64.heads]) hE)⟩

/-- RUBI 8.1 #64, over ℂ. -/
theorem rule64_v2fractional_complex : CRule.HoldsFX rule64.heads rule64 .complex :=
  ⟨by simp [Supported, rule64.heads, Heads.erfi], fun E hE => rule64_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E)
    (IsErfi.complex (by simp [rule64.heads]) hE)⟩

/-- RUBI 8.1 #65, in any interpretation with these laws. -/
theorem rule65_holdsF (K : PowerCalc I P) (C : FunCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivRecHoldsF I P "x" rule65.conditions rule65.body rule65.result rule65.integrals := by
  intro env hcs t hF
  simp [rule65, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.cosh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #65, over ℝ. -/
theorem rule65_v2fractional_real : CRule.HoldsFX rule65.heads rule65 .real :=
  ⟨by simp [Supported, rule65.heads, Heads.erf], fun E hE => rule65_holdsF (PowerCalc.realWith E) (FunCalc.realWith E)
    (IsErf.real (by simp [rule65.heads]) hE)⟩

/-- RUBI 8.1 #65, over ℂ. -/
theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex :=
  ⟨by simp [Supported, rule65.heads, Heads.erf], fun E hE => rule65_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E)
    (IsErf.complex (by simp [rule65.heads]) hE)⟩

/-- RUBI 8.1 #66, in any interpretation with these laws. -/
theorem rule66_holdsF (K : PowerCalc I P) (C : FunCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivRecHoldsF I P "x" rule66.conditions rule66.body rule66.result rule66.integrals := by
  intro env hcs t hF
  simp [rule66, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.cosh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #66, over ℝ. -/
theorem rule66_v2fractional_real : CRule.HoldsFX rule66.heads rule66 .real :=
  ⟨by simp [Supported, rule66.heads, Heads.erfc], fun E hE => rule66_holdsF (PowerCalc.realWith E) (FunCalc.realWith E)
    (IsErfc.real (by simp [rule66.heads]) hE)⟩

/-- RUBI 8.1 #66, over ℂ. -/
theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex :=
  ⟨by simp [Supported, rule66.heads, Heads.erfc], fun E hE => rule66_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E)
    (IsErfc.complex (by simp [rule66.heads]) hE)⟩

/-- RUBI 8.1 #67, in any interpretation with these laws. -/
theorem rule67_holdsF (K : PowerCalc I P) (C : FunCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivRecHoldsF I P "x" rule67.conditions rule67.body rule67.result rule67.integrals := by
  intro env hcs t hF
  simp [rule67, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.cosh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

/-- RUBI 8.1 #67, over ℝ. -/
theorem rule67_v2fractional_real : CRule.HoldsFX rule67.heads rule67 .real :=
  ⟨by simp [Supported, rule67.heads, Heads.erfi], fun E hE => rule67_holdsF (PowerCalc.realWith E) (FunCalc.realWith E)
    (IsErfi.real (by simp [rule67.heads]) hE)⟩

/-- RUBI 8.1 #67, over ℂ. -/
theorem rule67_v2fractional_complex : CRule.HoldsFX rule67.heads rule67 .complex :=
  ⟨by simp [Supported, rule67.heads, Heads.erfi], fun E hE => rule67_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E)
    (IsErfi.complex (by simp [rule67.heads]) hE)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule49` over ℂ, off the branch cuts. -/
theorem rule49_v2fractional_complex : CRule.HoldsFX rule49.heads rule49 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule49.heads, Heads.erf])
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule49]) (by simp [rule49])
      (by decide) (by decide))
    fun E hE => let L := Laws.offLog E
      let S := SignCalc.complex E
      let H := IsErf.complex (by simp [rule49.heads]) hE
      rule49_holdsF L.pow L.fn (LogCalc.offLog E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

/-- `rule50` over ℂ, off the branch cuts. -/
theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule50.heads, Heads.erfc])
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule50]) (by simp [rule50])
      (by decide) (by decide))
    fun E hE => let L := Laws.offLog E
      let S := SignCalc.complex E
      let H := IsErfc.complex (by simp [rule50.heads]) hE
      rule50_holdsF L.pow L.fn (LogCalc.offLog E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

/-- `rule51` over ℂ, off the branch cuts. -/
theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule51.heads, Heads.erfi])
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule51]) (by simp [rule51])
      (by decide) (by decide))
    fun E hE => let L := Laws.offLog E
      let S := SignCalc.complex E
      let H := IsErfi.complex (by simp [rule51.heads]) hE
      rule51_holdsF L.pow (LogCalc.offLog E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

/-- `rule53` over ℂ, off the branch cuts. -/
theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule53.heads, Heads.erf])
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule53]) (by simp [rule53])
      (by decide) (by decide))
    fun E hE => let L := Laws.offLog E
      let S := SignCalc.complex E
      let H := IsErf.complex (by simp [rule53.heads]) hE
      rule53_holdsF L.pow L.fn (LogCalc.offLog E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

/-- `rule54` over ℂ, off the branch cuts. -/
theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule54.heads, Heads.erfc])
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule54]) (by simp [rule54])
      (by decide) (by decide))
    fun E hE => let L := Laws.offLog E
      let S := SignCalc.complex E
      let H := IsErfc.complex (by simp [rule54.heads]) hE
      rule54_holdsF L.pow L.fn (LogCalc.offLog E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

/-- `rule55` over ℂ, off the branch cuts. -/
theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule55.heads, Heads.erfi])
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule55]) (by simp [rule55])
      (by decide) (by decide))
    fun E hE => let L := Laws.offLog E
      let S := SignCalc.complex E
      let H := IsErfi.complex (by simp [rule55.heads]) hE
      rule55_holdsF L.pow (LogCalc.offLog E) ⟨S.sin_neg, S.cos_neg, S.pi_ne, S.rootPi, S.rootPi_ne, S.rootPi_sq, S.lt_int⟩ ⟨H.head, H.dom, H.deriv⟩

end

end OSR.Rubi.S8_1
