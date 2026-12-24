module

public import OSR.Rubi.C8.S8_5.Lemmas
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Rubi.C8.S8_5.Stated

@[expose] public section
noncomputable section

/-! # Rubi section 8.5: proofs (core v2 layout, docs/core-v2.md)

Integrations by parts with `SinhIntegral` or `CoshIntegral` at `a + b x`.  In the rules with `CoshIntegral`
the argument is nonzero wherever the integrand is defined, so the remaining integrand, which
divides by it, is defined there too. -/

namespace OSR.Rubi.S8_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule1_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u) :
    AntiderivHoldsUnderF I P "x" rule1.conditions rule1.body rule1.result := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.affine_mul (b := b) hF.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (((hasDerivAt_add_mul a b t).fun_mul hG).mul_const b⁻¹).fun_add
    (((hasDerivAt_affine_arg hc a b t)).const_mul (-1 * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  field_simp
  ring

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule1_holdsF (PowerCalc.realWith E) (sinhIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨sinhIntegral_supported_complex, fun E hE => rule1_holdsF (PowerCalc.complexWith E) (sinhIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial)⟩

theorem rule2_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    AntiderivHoldsUnderF I P "x" rule2.conditions rule2.body rule2.result := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.affine_mul (b := b) hF.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (((hasDerivAt_add_mul a b t).fun_mul hG).mul_const b⁻¹).fun_add
    (((hasDerivAt_affine_arg hs a b t)).const_mul (-1 * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  field_simp
  ring

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule2_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨coshIntegral_supported_complex, fun E hE => rule2_holdsF (PowerCalc.complexWith E) (coshIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rule6_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body
      rule6.result rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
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

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule6_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨coshIntegral_supported_complex, fun E hE => rule6_holdsF (PowerCalc.complexWith E) (coshIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rule7_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body
      rule7.result rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.affine_mul (b := b) hF.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_add_mul a b t).fun_mul (hG.fun_pow 2)).mul_const b⁻¹).fun_add (hΦ.const_mul (-2))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  push_cast
  field_simp
  ring

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule7_holdsF (PowerCalc.realWith E) (sinhIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨sinhIntegral_supported_complex, fun E hE => rule7_holdsF (PowerCalc.complexWith E) (sinhIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial)⟩

theorem rule8_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body
      rule8.result rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨G', hG, hf⟩ := ic.affine_mul (b := b) hF.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_add_mul a b t).fun_mul (hG.fun_pow 2)).mul_const b⁻¹).fun_add (hΦ.const_mul (-2))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [← hf]
  push_cast
  field_simp
  ring

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule8_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨coshIntegral_supported_complex, fun E hE => rule8_holdsF (PowerCalc.complexWith E) (coshIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rule11_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body
      rule11.result rule11.integrals := by
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, hm, hd, -, hb⟩ := hcs
  replace hm := h1 m hm
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e, hP⟩ := power_down K hp.self_of_nhds
  obtain ⟨G', hG, hf⟩ := ic.affine_mul (b := b) hD.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((((hasDerivAt_add_mul a b t).fun_mul hP).fun_mul (hG.fun_pow 2)).mul_const
    ((m + 1)⁻¹ * b⁻¹))).fun_add (hΦ1.const_mul (-2 * (m + 1)⁻¹))).fun_add
    (hΦ2.const_mul ((b * c + -(a * d)) * m * ((m + 1)⁻¹ * b⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e, ← hf]
  push_cast
  field_simp
  ring

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule11_holdsF (PowerCalc.realWith E) (sinhIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ => lt_zero_add_one_ne_real)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨sinhIntegral_supported_complex, fun E hE => rule11_holdsF (PowerCalc.complexWith E) (sinhIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ => lt_zero_add_one_ne_complex)⟩

theorem rule12_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body
      rule12.result rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, hm, hd, -, hb⟩ := hcs
  replace hm := h1 m hm
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e, hP⟩ := power_down K hp.self_of_nhds
  obtain ⟨G', hG, hf⟩ := ic.affine_mul (b := b) hD.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((((hasDerivAt_add_mul a b t).fun_mul hP).fun_mul (hG.fun_pow 2)).mul_const
    ((m + 1)⁻¹ * b⁻¹))).fun_add (hΦ1.const_mul (-2 * (m + 1)⁻¹))).fun_add
    (hΦ2.const_mul ((b * c + -(a * d)) * m * ((m + 1)⁻¹ * b⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e, ← hf]
  push_cast
  field_simp
  ring

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule12_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h) (fun _ => lt_zero_add_one_ne_real)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨coshIntegral_supported_complex, fun E hE => rule12_holdsF (PowerCalc.complexWith E) (coshIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => lt_zero_add_one_ne_complex)⟩

theorem rule16_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body
      rule16.result rule16.integrals := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hG := ic.affine hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_affine_arg hs a b t).const_mul (1 * b⁻¹)).fun_mul hG).fun_add (hΦ.const_mul (-d * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule16_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨coshIntegral_supported_complex, fun E hE => rule16_holdsF (PowerCalc.complexWith E) (coshIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rule22_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body
      rule22.result rule22.integrals := by
  intro env hcs t hF
  simp [rule22, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hG := ic.affine hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((hasDerivAt_affine_arg hc a b t).const_mul (1 * b⁻¹)).fun_mul hG).fun_add (hΦ.const_mul (-d * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule22_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨coshIntegral_supported_complex, fun E hE => rule22_holdsF (PowerCalc.complexWith E) (coshIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rule18_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body
      rule18.result rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e1, hP⟩ := power_down K hp.self_of_nhds
  have hG := ic.affine hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := (((hP.fun_mul ((hasDerivAt_affine_arg hs a b t).const_mul (1 * b⁻¹))).fun_mul
    hG).fun_add (hΦ1.const_mul (-d * b⁻¹))).fun_add (hΦ2.const_mul (-f * m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1]
  have hb : b ≠ 0 := by tauto
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule18_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨coshIntegral_supported_complex, fun E hE => rule18_holdsF (PowerCalc.complexWith E) (coshIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rule24_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body
      rule24.result rule24.integrals := by
  intro env hcs t hF
  simp [rule24, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e1, hP⟩ := power_down K hp.self_of_nhds
  have hG := ic.affine hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := (((hP.fun_mul ((hasDerivAt_affine_arg hc a b t).const_mul (1 * b⁻¹))).fun_mul
    hG).fun_add (hΦ1.const_mul (-d * b⁻¹))).fun_add (hΦ2.const_mul (-f * m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1]
  have hb : b ≠ 0 := by tauto
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule24_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨coshIntegral_supported_complex, fun E hE => rule24_holdsF (PowerCalc.complexWith E) (coshIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h)⟩

theorem rule20_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0)
    (h1 : ∀ m, I.lt m (-1) → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body
      rule20.result rule20.integrals := by
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hm : m + 1 ≠ 0 := h1 m (by tauto)
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e1, hP⟩ := power_up K hp.self_of_nhds
  have hG := ic.affine hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((hP.fun_mul (hasDerivAt_affine_arg hc a b t)).fun_mul hG).mul_const
    ((m + 1)⁻¹ * f⁻¹)).fun_add (hΦ1.const_mul (-d * ((m + 1)⁻¹ * f⁻¹)))).fun_add
    (hΦ2.const_mul (-b * ((m + 1)⁻¹ * f⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1]
  have hb : b ≠ 0 := by tauto
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule20_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h) (fun _ => lt_neg_one_add_one_ne_real)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨coshIntegral_supported_complex, fun E hE => rule20_holdsF (PowerCalc.complexWith E) (coshIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => lt_neg_one_add_one_ne_complex)⟩

theorem rule26_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (hs : ∀ z, HasDerivAt (I.fn .sinh) (I.fn .cosh z) z)
    (hc : ∀ z, HasDerivAt (I.fn .cosh) (I.fn .sinh z) z)
    (fs : ∀ u, I.fnDefined .sinh u) (fc : ∀ u, I.fnDefined .cosh u)
    (h0 : ∀ u ∈ D, u ≠ 0)
    (h1 : ∀ m, I.lt m (-1) → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body
      rule26.result rule26.integrals := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fs, fc] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hm : m + 1 ≠ 0 := h1 m (by tauto)
  have hD : ∀ᶠ v in 𝓝 t, c + d * v ∈ D := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) := hD.mono fun v hv =>
    Or.inl (h0 _ hv)
  have hu := h0 _ hD.self_of_nhds
  have hw := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨e1, hP⟩ := power_up K hp.self_of_nhds
  have hG := ic.affine hD.self_of_nhds hu
  refine ⟨by tauto, fun Φ hΦ1 hΦ2 => ⟨by tauto, ?_⟩⟩
  have H := ((((hP.fun_mul (hasDerivAt_affine_arg hs a b t)).fun_mul hG).mul_const
    ((m + 1)⁻¹ * f⁻¹)).fun_add (hΦ1.const_mul (-d * ((m + 1)⁻¹ * f⁻¹)))).fun_add
    (hΦ2.const_mul (-b * ((m + 1)⁻¹ * f⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  rw [e1]
  have hb : b ≠ 0 := by tauto
  have hf : f ≠ 0 := by tauto
  field_simp
  ring

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule26_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => ne_of_gt h) (fun _ => lt_neg_one_add_one_ne_real)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨coshIntegral_supported_complex, fun E hE => rule26_holdsF (PowerCalc.complexWith E) (coshIntegralCalc_complex hE)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh (fun _ => trivial) (fun _ => trivial) (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => lt_neg_one_add_one_ne_complex)⟩

end

end OSR.Rubi.S8_5
