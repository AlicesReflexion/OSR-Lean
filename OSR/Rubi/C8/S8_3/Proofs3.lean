module

public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Toolkit.LogIntegral
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Rubi.C8.S8_3.Stated

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: proofs (core v2 layout, docs/core-v2.md)

Integrations by parts with `ExpIntegralEi` or `LogIntegral` at `a + b x`. -/

namespace OSR.Rubi.S8_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule10_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z) :
    AntiderivHoldsUnderF I P "x" rule10.conditions rule10.body rule10.result := by
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.affine_mul (b := b) hF.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (((hasDerivAt_add_mul a b t).fun_mul hG).mul_const b⁻¹).fun_add
    ((hasDerivAt_affine_arg he a b t).const_mul (-1 * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  field_simp
  ring

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨expIntegralEi_supported_real, fun E hE => rule10_holdsF (PowerCalc.realWith E) (expIntegralEiCalc_real hE)
    (fun _ h => h) Real.hasDerivAt_exp⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨expIntegralEi_supported_complex, fun E hE => rule10_holdsF (PowerCalc.complexWith E) (expIntegralEiCalc_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp⟩

theorem rule13_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body
      rule13.result rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hm, hd, -, hb⟩ := hcs
  have hm : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬a + b * v = 0 ∨ P.powDefined (a + b * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  obtain ⟨e, hP⟩ := power_up K hp.self_of_nhds
  have hG := ic.affine hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((hP.fun_mul hG).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add (hΦ.const_mul (-b * ((m + 1)⁻¹ * d⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e]
  field_simp
  ring

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨expIntegralEi_supported_real, fun E hE => rule13_holdsF (PowerCalc.realWith E) (expIntegralEiCalc_real hE)
    (fun _ h => h) Real.hasDerivAt_exp⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨expIntegralEi_supported_complex, fun E hE => rule13_holdsF (PowerCalc.complexWith E) (expIntegralEiCalc_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp⟩

theorem rule14_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body
      rule14.result rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.affine_mul (b := b) hF.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_add_mul a b t).fun_mul (hG.fun_pow 2)).mul_const b⁻¹).fun_add (hΦ.const_mul (-2))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  push_cast
  field_simp
  ring

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨expIntegralEi_supported_real, fun E hE => rule14_holdsF (PowerCalc.realWith E) (expIntegralEiCalc_real hE)
    (fun _ h => h) Real.hasDerivAt_exp⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨expIntegralEi_supported_complex, fun E hE => rule14_holdsF (PowerCalc.complexWith E) (expIntegralEiCalc_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp⟩

theorem rule16_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body
      rule16.result rule16.integrals := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  have hm := h1 m (by tauto)
  have hD : ∀ᶠ v in 𝓝 t, a + b * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined v m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m (-1) hv
  have hw := K.ne_zero _ _ hp.self_of_nhds
  have hp2 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  obtain ⟨e, hP⟩ := power_down (a := 0) (b := 1) (t := t) K (by simpa using hp.self_of_nhds)
  simp only [zero_add, one_mul, mul_one] at e hP
  obtain ⟨e1, hQ⟩ := power_up (a := 0) (b := 1) (t := t) K (by simpa using hp.self_of_nhds)
  simp only [zero_add, one_mul, mul_one] at e1 hQ
  obtain ⟨G', hG, hf⟩ := ic.affine_mul (b := b) hD.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((hQ.fun_mul (hG.fun_pow 2)).mul_const (m + 1)⁻¹).fun_add
    (((hP.const_mul a).fun_mul (hG.fun_pow 2)).mul_const ((m + 1)⁻¹ * b⁻¹))).fun_add
    (hΦ1.const_mul (-2 * (m + 1)⁻¹))).fun_add (hΦ2.const_mul (-a * m * ((m + 1)⁻¹ * b⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1, e, ← hf]
  have hb : b ≠ 0 := by tauto
  push_cast
  field_simp
  ring

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨expIntegralEi_supported_real, fun E hE => rule16_holdsF (PowerCalc.realWith E) (expIntegralEiCalc_real hE)
    (fun _ h => h) Real.hasDerivAt_exp
    (fun _ => lt_zero_add_one_ne_real)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨expIntegralEi_supported_complex, fun E hE => rule16_holdsF (PowerCalc.complexWith E) (expIntegralEiCalc_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp
    (fun _ => lt_zero_add_one_ne_complex)⟩

theorem rule18_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z)
    (ha : ∀ u v, I.exp (u + v) = I.exp u * I.exp v) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body
      rule18.result rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hx : I.exp (a + c + (b + d) * t) = I.exp (a + b * t) * I.exp (c + d * t) := by
    rw [← ha]; ring_nf
  have hG := ic.affine hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_affine_arg he a b t).fun_mul hG).mul_const b⁻¹).fun_add (hΦ.const_mul (-d * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [hx]
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨expIntegralEi_supported_real, fun E hE => rule18_holdsF (PowerCalc.realWith E) (expIntegralEiCalc_real hE)
    (fun _ h => h) Real.hasDerivAt_exp Real.exp_add⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨expIntegralEi_supported_complex, fun E hE => rule18_holdsF (PowerCalc.complexWith E) (expIntegralEiCalc_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp Complex.exp_add⟩

theorem rule19_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z)
    (ha : ∀ u v, I.exp (u + v) = I.exp u * I.exp v) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body
      rule19.result rule19.integrals := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined v m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m (-1) hv
  have hw := K.ne_zero _ _ hp.self_of_nhds
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hx : I.exp (a + c + (b + d) * t) = I.exp (a + b * t) * I.exp (c + d * t) := by
    rw [← ha]; ring_nf
  obtain ⟨e, hP⟩ := power_down (a := 0) (b := 1) (t := t) K (by simpa using hp.self_of_nhds)
  simp only [zero_add, one_mul, mul_one] at e hP
  have hG := ic.affine hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((hP.fun_mul (hasDerivAt_affine_arg he a b t)).fun_mul hG).mul_const b⁻¹).fun_add
    (hΦ1.const_mul (-d * b⁻¹))).fun_add (hΦ2.const_mul (-m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [hx, e]
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨expIntegralEi_supported_real, fun E hE => rule19_holdsF (PowerCalc.realWith E) (expIntegralEiCalc_real hE)
    (fun _ h => h) Real.hasDerivAt_exp Real.exp_add⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨expIntegralEi_supported_complex, fun E hE => rule19_holdsF (PowerCalc.complexWith E) (expIntegralEiCalc_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp Complex.exp_add⟩

theorem rule20_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h0 : ∀ u ∈ D, u ≠ 0) (he : ∀ z, HasDerivAt I.exp (I.exp z) z)
    (ha : ∀ u v, I.exp (u + v) = I.exp u * I.exp v)
    (h1 : ∀ m, I.lt m (-1) → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body
      rule20.result rule20.integrals := by
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hm := h1 m (by tauto)
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined v m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  have hw := K.ne_zero _ _ hp.self_of_nhds
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hx : I.exp (a + c + (b + d) * t) = I.exp (a + b * t) * I.exp (c + d * t) := by
    rw [← ha]; ring_nf
  obtain ⟨e, hP⟩ := power_up (a := 0) (b := 1) (t := t) K (by simpa using hp.self_of_nhds)
  simp only [zero_add, one_mul, mul_one] at e hP
  have hG := ic.affine hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((hP.fun_mul (hasDerivAt_affine_arg he a b t)).fun_mul hG).mul_const (m + 1)⁻¹).fun_add
    (hΦ1.const_mul (-d * (m + 1)⁻¹))).fun_add (hΦ2.const_mul (-b * (m + 1)⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [hx, e]
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨expIntegralEi_supported_real, fun E hE => rule20_holdsF (PowerCalc.realWith E) (expIntegralEiCalc_real hE)
    (fun _ h => h) Real.hasDerivAt_exp Real.exp_add
    (fun _ => lt_neg_one_add_one_ne_real)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨expIntegralEi_supported_complex, fun E hE => rule20_holdsF (PowerCalc.complexWith E) (expIntegralEiCalc_complex hE)
    (fun _ h => Complex.slitPlane_ne_zero h) Complex.hasDerivAt_exp Complex.exp_add
    (fun _ => lt_neg_one_add_one_ne_complex)⟩

theorem rule27_holdsF (K : PowerCalc I P) (lc : LogIntegralCalc I G D) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body
      rule27.result rule27.integrals := by
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hm, hd, -, hb⟩ := hcs
  have hm : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hl : ∀ᶠ v in 𝓝 t, I.lnDefined (a + b * v) := hD.mono fun v hv => (lc.ln _ hv).1
  have hi : ∀ᶠ v in 𝓝 t, ¬I.ln (a + b * v) = 0 ∨ P.powDefined (I.ln (a + b * v)) (-1) :=
    hD.mono fun v hv => Or.inl (lc.ln _ hv).2.1
  obtain ⟨e, hP⟩ := power_up K hp.self_of_nhds
  have hw := K.ne_zero _ _ hp.self_of_nhds
  have h0 := (lc.ln _ hD.self_of_nhds).2.1
  have hG : HasDerivAt (fun v => G (a + b * v)) ((I.ln (a + b * t))⁻¹ * b) t :=
    (lc.deriv _ hD.self_of_nhds).comp t (hasDerivAt_add_mul a b t)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((hP.fun_mul hG).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add (hΦ.const_mul (-b * ((m + 1)⁻¹ * d⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e]
  field_simp
  ring

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨logIntegral_supported_real, fun E hE => rule27_holdsF (PowerCalc.realWith E) (LogIntegralCalc.real hE)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨logIntegral_supported_complex, fun E hE => rule27_holdsF (PowerCalc.complexWith E) (LogIntegralCalc.complex hE)⟩

end

end OSR.Rubi.S8_3
