module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Handoff.ConstantFactor
public import OSR.Handoff.Lp39HyperRules
public import OSR.Handoff.Lp40HyperRules
public import OSR.Handoff.Lp42HyperRules
public import OSR.Handoff.Lp43HyperRules
public import OSR.Handoff.Lp44HyperRules
public import OSR.Handoff.Lp45HyperRules
public import OSR.Handoff.Lp46HyperRules
public import OSR.Handoff.Lp50HyperRules
public import OSR.Handoff.Lp51HyperRules
public import OSR.Handoff.Lp52HyperRules
public import OSR.Handoff.Lp54AngleRules
public import OSR.Handoff.Lp56HyperRules
public import OSR.Handoff.Lp56Rules
public import OSR.Handoff.Lp56ShiftRules
public import OSR.IntegrationCorrected
public import OSR.IntegrationNum1.InverseHyperbolic
public import OSR.IntegrationRec124
public import OSR.IntegrationRec125
public import OSR.IntegrationRec126
public import OSR.IntegrationRec127
public import OSR.IntegrationRec128
public import OSR.IntegrationRec131
public import OSR.IntegrationRec136
public import OSR.IntegrationRec137
public import OSR.IntegrationRec139
public import OSR.IntegrationRec140
public import OSR.IntegrationRec141
public import OSR.IntegrationRec142
public import OSR.IntegrationRec149
public import OSR.IntegrationRec150
public import OSR.IntegrationRec152
public import OSR.IntegrationRec166
public import OSR.IntegrationRec171
public import OSR.IntegrationRec179
public import OSR.IntegrationRec180
public import OSR.IntegrationRec182
public import OSR.IntegrationRec183
public import OSR.IntegrationRec187
public import OSR.IntegrationRec192
public import OSR.IntegrationRec194
public import OSR.IntegrationRec195
public import OSR.IntegrationRec196

@[expose] public section

/-! # RUBI chapter 7: inverse hyperbolic functions

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section7

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

private theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

private theorem real_ordb : (∀ a, Interp.real.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
    ∀ a, Interp.real.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0 := by
  refine ⟨fun a (h : a < -2) => ⟨?_, ?_, ?_⟩, fun a (h : 2 < a) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

private theorem complex_ordb : (∀ a, Interp.complex.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
    ∀ a, Interp.complex.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

/-- Over `ℝ`, the exponential of a multiple of `artanh` is a quotient of powers. -/
structure ArtanhExp (I : Interp 𝕜) (P : PowerExt I) : Prop where
  int : ∀ u q, I.fnDefined .arctanh u → P.powDefined (1 + u) q ∧ P.powDefined (1 + -u) q ∧
    I.exp (2 * q * I.fn .arctanh u) = P.pow (1 + u) q * (P.pow (1 + -u) q)⁻¹
  odd : ∀ u q, I.fnDefined .arctanh u → P.powDefined (1 + u) (q + 1) ∧
    P.powDefined (1 + -u) q ∧ I.rootDefined (1 + -(u ^ 2)) 2 ∧ I.root (1 + -(u ^ 2)) 2 ≠ 0 ∧
    I.exp ((2 * q + 1) * I.fn .arctanh u) =
      P.pow (1 + u) (q + 1) * (P.pow (1 + -u) q * I.root (1 + -(u ^ 2)) 2)⁻¹
  split : ∀ c u p q, I.fnDefined .arctanh u → P.powDefined (c * (1 + -(u ^ 2))) p →
    P.powDefined (1 + -u) (p + -q) ∧ P.powDefined (1 + u) (p + q) ∧ P.powDefined c p ∧
    P.pow (c * (1 + -(u ^ 2))) p * I.exp (2 * q * I.fn .arctanh u) =
      P.pow c p * (P.pow (1 + -u) (p + -q) * P.pow (1 + u) (p + q))

theorem artanh_parts {u : ℝ} (h : Interp.real.fnDefined .arctanh u) :
    0 < 1 + u ∧ 0 < 1 + -u ∧ 0 < 1 + -(u ^ 2) ∧ 1 + -(u ^ 2) = (1 + u) * (1 + -u) ∧
    ∀ q : ℝ, Real.exp (2 * q * Interp.real.fn .arctanh u) = (1 + u) ^ q * ((1 + -u) ^ q)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := InvValues.real.arctanh_ln u h
  have h1 : 0 < 1 + u := by linarith [(show -1 < u ∧ u < 1 from h).1]
  have h2 : 0 < 1 + -u := by linarith [(show -1 < u ∧ u < 1 from h).2]
  have h4 : 1 + -(u ^ 2) = (1 + u) * (1 + -u) := by ring
  refine ⟨h1, h2, h4 ▸ mul_pos h1 h2, h4, fun q => ?_⟩
  rw [h3, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  show 2 * q * (2⁻¹ * Real.log (1 + u) + -(2⁻¹ * Real.log (1 + -u))) = _
  ring

theorem ArtanhExp.real : ArtanhExp Interp.real PowerExt.real where
  int u q h := by
    obtain ⟨h1, h2, -, -, h5⟩ := artanh_parts h
    exact ⟨Or.inl h1, Or.inl h2, h5 q⟩
  odd u q h := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := artanh_parts h
    refine ⟨Or.inl h1, Or.inl h2, ⟨(intValue?_eq _ _).2 (by norm_num), h3.le⟩,
      (Real.sqrt_pos.2 h3).ne', ?_⟩
    show Real.exp ((2 * q + 1) * _) = (1 + u) ^ (q + 1) * ((1 + -u) ^ q * √(1 + -(u ^ 2)))⁻¹
    rw [show 2 * q + 1 = 2 * (q + 2⁻¹) by ring, h5, h4, Real.sqrt_mul h1.le, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, show q + 1 = (q + 2⁻¹) + 1 / 2 by ring, Real.rpow_add h1 (q + 2⁻¹),
      show q + (2 : ℝ)⁻¹ = q + 1 / 2 by norm_num, Real.rpow_add h2]
    have := (Real.rpow_pos_of_pos h1 (1 / 2)).ne'
    field_simp
  split c u p q h hd := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := artanh_parts h
    have h6 := PowerAlg.real.mul_base (1 + -(u ^ 2)) c p (Or.inr h3) (by rw [mul_comm]; exact hd)
    have hc : PowerExt.real.powDefined c p := by
      rcases hd with hd | ⟨hd, k, hk⟩
      · exact Or.inl ((pos_iff_pos_of_mul_pos hd).2 h3)
      · exact Or.inr ⟨left_ne_zero_of_mul hd, k, hk⟩
    refine ⟨Or.inl h2, Or.inl h1, hc, ?_⟩
    rw [mul_comm c, (h6 hc).2]
    show (1 + -(u ^ 2)) ^ p * c ^ p * Real.exp _ =
      c ^ p * ((1 + -u) ^ (p + -q) * (1 + u) ^ (p + q))
    rw [h5, h4, Real.mul_rpow h1.le h2.le, Real.rpow_add h1, Real.rpow_add h2, Real.rpow_neg h2.le]
    ring

variable [CharZero 𝕜]

/-- 7.3.1 #152: splitting into two integrals. -/
private theorem rubi731r152_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec128.rubi731r152.conditions
      IntegrationRec128.rubi731r152.body IntegrationRec128.rubi731r152.result
      IntegrationRec128.rubi731r152.integrals := by
  intro env _ t hF
  simp [IntegrationRec128.rubi731r152, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  ring

theorem rubi731r152_holdsF_real : IntegrationRec128.rubi731r152.HoldsF .real :=
  rubi731r152_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real LogCalc.real

/-- 7.3.1 #168: rewriting as another integral. -/
private theorem rubi731r168_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec131.rubi731r168.conditions
      IntegrationRec131.rubi731r168.body IntegrationRec131.rubi731r168.result
      IntegrationRec131.rubi731r168.integrals := by
  intro env _ t hF
  simp [IntegrationRec131.rubi731r168, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (chain (f := fun v => c * P.pow v n)
    (ic.arctanh_at _ hbb.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2) ^ 2) = 1 + (-(c ^ 2 * W2 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  field_simp
  grind

theorem rubi731r168_holdsF_real : IntegrationRec131.rubi731r168.HoldsF .real :=
  rubi731r168_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem rubi731r168_holdsF_complex : IntegrationRec131.rubi731r168.HoldsF .complex :=
  rubi731r168_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

/-- 7.3.1 #109: lowering `p` by 1. -/
private theorem rubi731r109_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec136.rubi731r109.conditions
      IntegrationRec136.rubi731r109.body IntegrationRec136.rubi731r109.result
      IntegrationRec136.rubi731r109.integrals := by
  intro env hcs t hF
  simp [IntegrationRec136.rubi731r109, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbai0 := K.ne_of_closed_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (x * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbai] with x hba hbb hbc hbd hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_of_closed_neg_one hbai
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬x = 0 ∨ P.powDefined (d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbai] with x hba hbb hbc hbd hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_of_closed_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v))
    hbb.self_of_nhds (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbai hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arctanh (c * t) = z2 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz2 : a + b * z2 = z2 at *
  have hbda_t : t ≠ 0 := by
    rintro rfl
    simp at hbda0
  field_simp
  subst hz2
  grind

theorem rubi731r109_holdsF_real : IntegrationRec136.rubi731r109.HoldsF .real :=
  rubi731r109_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r109_holdsF_complex : IntegrationRec136.rubi731r109.HoldsF .complex :=
  rubi731r109_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #111: splitting into two integrals. -/
private theorem rubi731r111_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec137.rubi731r111.conditions
      IntegrationRec137.rubi731r111.body IntegrationRec137.rubi731r111.result
      IntegrationRec137.rubi731r111.integrals := by
  intro env hcs t hF
  simp [IntegrationRec137.rubi731r111, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hl1, hn1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬m + 1 = 0 := by grind
  have hg4 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbd.self_of_nhds hbeu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v))
    hbc.self_of_nhds (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arctanh (c * t) = z2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi731r111_holdsF_real : IntegrationRec137.rubi731r111.HoldsF .real :=
  rubi731r111_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real real_ord

theorem rubi731r111_holdsF_complex : IntegrationRec137.rubi731r111.HoldsF .complex :=
  rubi731r111_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 7.3.1 #127: splitting into two integrals. -/
private theorem rubi731r127_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec139.rubi731r127.conditions
      IntegrationRec139.rubi731r127.body IntegrationRec139.rubi731r127.result
      IntegrationRec139.rubi731r127.integrals := by
  intro env _ t hF
  simp [IntegrationRec139.rubi731r127, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbci h1 h2
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  field_simp

theorem rubi731r127_holdsF_real : IntegrationRec139.rubi731r127.HoldsF .real :=
  rubi731r127_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi731r127_holdsF_complex : IntegrationRec139.rubi731r127.HoldsF .complex :=
  rubi731r127_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #150: splitting into two integrals. -/
private theorem rubi731r150_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (iv : InvValues I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec139.rubi731r150.conditions
      IntegrationRec139.rubi731r150.body IntegrationRec139.rubi731r150.result
      IntegrationRec139.rubi731r150.integrals := by
  intro env _ t hF
  simp [IntegrationRec139.rubi731r150, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + c * P.pow x n) := hbd.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + (c * P.pow x n) = 1 + c * P.pow x n by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(c * P.pow x n)) := hbd.mono fun x h => by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -(c * P.pow x n) = 1 + -(c * P.pow x n) by ring] at h
  have hlc := (iv.arctanh_ln _ hbd.self_of_nhds).2.2
  have hld : 1 + (c * P.pow t n) = 1 + c * P.pow t n := by ring
  have hle : 1 + -(c * P.pow t n) = 1 + -(c * P.pow t n) := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]
  ring

theorem rubi731r150_holdsF_real : IntegrationRec139.rubi731r150.HoldsF .real :=
  rubi731r150_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real InvValues.real
    LogCalc.real

/-- 7.3.1 #25: splitting into two integrals. -/
private theorem rubi731r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec140.rubi731r25.conditions
      IntegrationRec140.rubi731r25.body IntegrationRec140.rubi731r25.result
      IntegrationRec140.rubi731r25.integrals := by
  intro env hcs t hF
  simp [IntegrationRec140.rubi731r25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, he1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi731r25_holdsF_real : IntegrationRec140.rubi731r25.HoldsF .real :=
  rubi731r25_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real real_ord

theorem rubi731r25_holdsF_complex : IntegrationRec140.rubi731r25.HoldsF .complex :=
  rubi731r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

/-- 7.3.1 #115: splitting into two integrals. -/
private theorem rubi731r115_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec141.rubi731r115.conditions
      IntegrationRec141.rubi731r115.body IntegrationRec141.rubi731r115.result
      IntegrationRec141.rubi731r115.integrals := by
  intro env hcs t hF
  simp [IntegrationRec141.rubi731r115, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, hi2, hl1, hi3, ho1, hn1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W3 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi731r115_holdsF_real : IntegrationRec141.rubi731r115.HoldsF .real :=
  rubi731r115_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real real_ord

theorem rubi731r115_holdsF_complex : IntegrationRec141.rubi731r115.HoldsF .complex :=
  rubi731r115_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 7.3.1 #35: closed form. -/
private theorem rubi731r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi731r35Nondeg.conditions
      IntegrationNum1.rubi731r35Nondeg.body IntegrationNum1.rubi731r35Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r35Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_of_closed_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p * (a + b * I.fn Op1.arctanh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbai hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rubi731r35Nondeg_holdsF_real : IntegrationNum1.rubi731r35Nondeg.HoldsF .real :=
  rubi731r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi731r35Nondeg_holdsF_complex : IntegrationNum1.rubi731r35Nondeg.HoldsF .complex :=
  rubi731r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #36: closed form. -/
private theorem rubi731r36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi731r36Nondeg.conditions
      IntegrationNum1.rubi731r36Nondeg.body IntegrationNum1.rubi731r36Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r36Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hd1.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rubi731r36Nondeg_holdsF_real : IntegrationNum1.rubi731r36Nondeg.HoldsF .real :=
  rubi731r36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi731r36Nondeg_holdsF_complex : IntegrationNum1.rubi731r36Nondeg.HoldsF .complex :=
  rubi731r36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #17: raising `q` by 1. -/
private theorem rubi731r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r17Nondeg.conditions
      IntegrationNum1.rubi731r17Nondeg.body IntegrationNum1.rubi731r17Nondeg.result
      IntegrationNum1.rubi731r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi731r17Nondeg_holdsF_real : IntegrationNum1.rubi731r17Nondeg.HoldsF .real :=
  rubi731r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi731r17Nondeg_holdsF_complex : IntegrationNum1.rubi731r17Nondeg.HoldsF .complex :=
  rubi731r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #123: raising `q` by 1. -/
private theorem rubi731r123Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r123Nondeg.conditions
      IntegrationNum1.rubi731r123Nondeg.body IntegrationNum1.rubi731r123Nondeg.result
      IntegrationNum1.rubi731r123Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r123Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi731r123Nondeg_holdsF_real : IntegrationNum1.rubi731r123Nondeg.HoldsF .real :=
  rubi731r123Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi731r123Nondeg_holdsF_complex : IntegrationNum1.rubi731r123Nondeg.HoldsF .complex :=
  rubi731r123Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #124: raising `q` by 1. -/
private theorem rubi731r124Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r124Nondeg.conditions
      IntegrationNum1.rubi731r124Nondeg.body IntegrationNum1.rubi731r124Nondeg.result
      IntegrationNum1.rubi731r124Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r124Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_of_closed_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi731r124Nondeg_holdsF_real : IntegrationNum1.rubi731r124Nondeg.HoldsF .real :=
  rubi731r124Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi731r124Nondeg_holdsF_complex : IntegrationNum1.rubi731r124Nondeg.HoldsF .complex :=
  rubi731r124Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #18: raising `q` by 1. -/
private theorem rubi731r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r18Nondeg.conditions
      IntegrationNum1.rubi731r18Nondeg.body IntegrationNum1.rubi731r18Nondeg.result
      IntegrationNum1.rubi731r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_of_closed_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi731r18Nondeg_holdsF_real : IntegrationNum1.rubi731r18Nondeg.HoldsF .real :=
  rubi731r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi731r18Nondeg_holdsF_complex : IntegrationNum1.rubi731r18Nondeg.HoldsF .complex :=
  rubi731r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #29: lowering `q` by 1. -/
private theorem rubi731r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r29Nondeg.conditions
      IntegrationNum1.rubi731r29Nondeg.body IntegrationNum1.rubi731r29Nondeg.result
      IntegrationNum1.rubi731r29Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r29Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q /
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 := by
    rw [K.pow_shift hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hw1 : 2 * q + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi731r29Nondeg_holdsF_real : IntegrationNum1.rubi731r29Nondeg.HoldsF .real :=
  rubi731r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r29Nondeg_holdsF_complex : IntegrationNum1.rubi731r29Nondeg.HoldsF .complex :=
  rubi731r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #47: raising `q` by 1. -/
private theorem rubi731r47Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r47Nondeg.conditions
      IntegrationNum1.rubi731r47Nondeg.body IntegrationNum1.rubi731r47Nondeg.result
      IntegrationNum1.rubi731r47Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r47Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const
    _).fun_neg).fun_add (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi731r47Nondeg_holdsF_real : IntegrationNum1.rubi731r47Nondeg.HoldsF .real :=
  rubi731r47Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real real_ord

theorem rubi731r47Nondeg_holdsF_complex : IntegrationNum1.rubi731r47Nondeg.HoldsF .complex :=
  rubi731r47Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    complex_ord

/-- 7.3.1 #73: rewriting as another integral. -/
private theorem rubi731r73Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r73Nondeg.conditions
      IntegrationNum1.rubi731r73Nondeg.body IntegrationNum1.rubi731r73Nondeg.result
      IntegrationNum1.rubi731r73Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r73Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbai0 := K.ne_of_closed_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬1 + c * x = 0 ∨ P.powDefined (x * (1 + c * x)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_of_closed_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p * (a + b * I.fn Op1.arctanh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbai hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi731r73Nondeg_holdsF_real : IntegrationNum1.rubi731r73Nondeg.HoldsF .real :=
  rubi731r73Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r73Nondeg_holdsF_complex : IntegrationNum1.rubi731r73Nondeg.HoldsF .complex :=
  rubi731r73Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #79: lowering `p` by 1. -/
private theorem rubi731r79Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r79Nondeg.conditions
      IntegrationNum1.rubi731r79Nondeg.body IntegrationNum1.rubi731r79Nondeg.result
      IntegrationNum1.rubi731r79Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r79Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W4 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi731r79Nondeg_holdsF_real : IntegrationNum1.rubi731r79Nondeg.HoldsF .real :=
  rubi731r79Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r79Nondeg_holdsF_complex : IntegrationNum1.rubi731r79Nondeg.HoldsF .complex :=
  rubi731r79Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #74: rewriting as another integral. -/
private theorem rubi731r74Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r74Nondeg.conditions
      IntegrationNum1.rubi731r74Nondeg.body IntegrationNum1.rubi731r74Nondeg.result
      IntegrationNum1.rubi731r74Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r74Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬1 + c * x = 0 ∨ P.powDefined (x * (1 + c * x)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹))
    hd1.self_of_nhds (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz5
  grind

theorem rubi731r74Nondeg_holdsF_real : IntegrationNum1.rubi731r74Nondeg.HoldsF .real :=
  rubi731r74Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r74Nondeg_holdsF_complex : IntegrationNum1.rubi731r74Nondeg.HoldsF .complex :=
  rubi731r74Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #80: lowering `p` by 1. -/
private theorem rubi731r80Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r80Nondeg.conditions
      IntegrationNum1.rubi731r80Nondeg.body IntegrationNum1.rubi731r80Nondeg.result
      IntegrationNum1.rubi731r80Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r80Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbd.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W4 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz6
  grind

theorem rubi731r80Nondeg_holdsF_real : IntegrationNum1.rubi731r80Nondeg.HoldsF .real :=
  rubi731r80Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r80Nondeg_holdsF_complex : IntegrationNum1.rubi731r80Nondeg.HoldsF .complex :=
  rubi731r80Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.1 #65: splitting into two integrals. -/
private theorem rubi731r65Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r65Nondeg.conditions
      IntegrationNum1.rubi731r65Nondeg.body IntegrationNum1.rubi731r65Nondeg.result
      IntegrationNum1.rubi731r65Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r65Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t ^ 2 = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi731r65Nondeg_holdsF_real : IntegrationNum1.rubi731r65Nondeg.HoldsF .real :=
  rubi731r65Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    real_ord

theorem rubi731r65Nondeg_holdsF_complex : IntegrationNum1.rubi731r65Nondeg.HoldsF .complex :=
  rubi731r65Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

/-- 7.3.1 #67: splitting into two integrals. -/
private theorem rubi731r67Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r67Nondeg.conditions
      IntegrationNum1.rubi731r67Nondeg.body IntegrationNum1.rubi731r67Nondeg.result
      IntegrationNum1.rubi731r67Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r67Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 2) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t ^ 2 = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi731r67Nondeg_holdsF_real : IntegrationNum1.rubi731r67Nondeg.HoldsF .real :=
  rubi731r67Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    real_ord

theorem rubi731r67Nondeg_holdsF_complex : IntegrationNum1.rubi731r67Nondeg.HoldsF .complex :=
  rubi731r67Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 7.3.1 #66: splitting into two integrals. -/
private theorem rubi731r66Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r66Nondeg.conditions
      IntegrationNum1.rubi731r66Nondeg.body IntegrationNum1.rubi731r66Nondeg.result
      IntegrationNum1.rubi731r66Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r66Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbci hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hz7 : d + e * t ^ 2 = z7 at *
  field_simp
  subst hz6 hz7
  grind

theorem rubi731r66Nondeg_holdsF_real : IntegrationNum1.rubi731r66Nondeg.HoldsF .real :=
  rubi731r66Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    real_ord

theorem rubi731r66Nondeg_holdsF_complex : IntegrationNum1.rubi731r66Nondeg.HoldsF .complex :=
  rubi731r66Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

/-- 7.3.1 #68: splitting into two integrals. -/
private theorem rubi731r68Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r68Nondeg.conditions
      IntegrationNum1.rubi731r68Nondeg.body IntegrationNum1.rubi731r68Nondeg.result
      IntegrationNum1.rubi731r68Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r68Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbci hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) (m + 2) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hz7 : d + e * t ^ 2 = z7 at *
  field_simp
  subst hz6 hz7
  grind

theorem rubi731r68Nondeg_holdsF_real : IntegrationNum1.rubi731r68Nondeg.HoldsF .real :=
  rubi731r68Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    real_ord

theorem rubi731r68Nondeg_holdsF_complex : IntegrationNum1.rubi731r68Nondeg.HoldsF .complex :=
  rubi731r68Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

/-- 7.3.1 #85: lowering `p` by 1. -/
private theorem rubi731r85Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r85Nondeg.conditions
      IntegrationNum1.rubi731r85Nondeg.body IntegrationNum1.rubi731r85Nondeg.result
      IntegrationNum1.rubi731r85Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r85Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_of_closed_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c ^ 2 = 0 ∧ ¬d = 0) ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * c ^ 2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_of_closed_neg_one hbc
    have hbc1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    have hbai0 := K.ne_of_closed_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd2.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add
    (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh
    (c * v)) hbb.self_of_nhds (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p * (a + b * I.fn Op1.arctanh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbai hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W3 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi731r85Nondeg_holdsF_real : IntegrationNum1.rubi731r85Nondeg.HoldsF .real :=
  rubi731r85Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r85Nondeg_holdsF_complex : IntegrationNum1.rubi731r85Nondeg.HoldsF .complex :=
  rubi731r85Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #86: lowering `p` by 1. -/
private theorem rubi731r86Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r86Nondeg.conditions
      IntegrationNum1.rubi731r86Nondeg.body IntegrationNum1.rubi731r86Nondeg.result
      IntegrationNum1.rubi731r86Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r86Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c ^ 2 = 0 ∧ ¬d = 0) ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * c ^ 2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹))
    hd2.self_of_nhds (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_neg).fun_add (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbc.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W3 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz5
  grind

theorem rubi731r86Nondeg_holdsF_real : IntegrationNum1.rubi731r86Nondeg.HoldsF .real :=
  rubi731r86Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r86Nondeg_holdsF_complex : IntegrationNum1.rubi731r86Nondeg.HoldsF .complex :=
  rubi731r86Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #43: lowering `p` by 1. -/
private theorem rubi731r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r43Nondeg.conditions
      IntegrationNum1.rubi731r43Nondeg.body IntegrationNum1.rubi731r43Nondeg.result
      IntegrationNum1.rubi731r43Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r43Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_of_closed_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_of_closed_neg_one hbc
    have hbc1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    have hbai0 := K.ne_of_closed_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbb.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v))
    hd2.self_of_nhds (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p * (a + b * I.fn Op1.arctanh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbai hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W3 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi731r43Nondeg_holdsF_real : IntegrationNum1.rubi731r43Nondeg.HoldsF .real :=
  rubi731r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r43Nondeg_holdsF_complex : IntegrationNum1.rubi731r43Nondeg.HoldsF .complex :=
  rubi731r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #44: lowering `p` by 1. -/
private theorem rubi731r44Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r44Nondeg.conditions
      IntegrationNum1.rubi731r44Nondeg.body IntegrationNum1.rubi731r44Nondeg.result
      IntegrationNum1.rubi731r44Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r44Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbc.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹))
    hd2.self_of_nhds (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W3 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz5
  grind

theorem rubi731r44Nondeg_holdsF_real : IntegrationNum1.rubi731r44Nondeg.HoldsF .real :=
  rubi731r44Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r44Nondeg_holdsF_complex : IntegrationNum1.rubi731r44Nondeg.HoldsF .complex :=
  rubi731r44Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #83: raising `q` by 1. -/
private theorem rubi731r83Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r83Nondeg.conditions
      IntegrationNum1.rubi731r83Nondeg.body IntegrationNum1.rubi731r83Nondeg.result
      IntegrationNum1.rubi731r83Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r83Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬q + 1 = 0 := by grind
  have hg3 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const
    _).fun_neg).fun_add (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi731r83Nondeg_holdsF_real : IntegrationNum1.rubi731r83Nondeg.HoldsF .real :=
  rubi731r83Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real real_ord

theorem rubi731r83Nondeg_holdsF_complex : IntegrationNum1.rubi731r83Nondeg.HoldsF .complex :=
  rubi731r83Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    complex_ord

/-- 7.3.1 #87: lowering `m` by 2 and raising `q` by 1. -/
private theorem rubi731r87Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r87Nondeg.conditions
      IntegrationNum1.rubi731r87Nondeg.body IntegrationNum1.rubi731r87Nondeg.result
      IntegrationNum1.rubi731r87Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r87Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi731r87Nondeg_holdsF_real : IntegrationNum1.rubi731r87Nondeg.HoldsF .real :=
  rubi731r87Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real real_ord

theorem rubi731r87Nondeg_holdsF_complex : IntegrationNum1.rubi731r87Nondeg.HoldsF .complex :=
  rubi731r87Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    complex_ord

/-- 7.3.1 #94: raising `m` by 1 and lowering `p` by 1. -/
private theorem rubi731r94Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r94Nondeg.conditions
      IntegrationNum1.rubi731r94Nondeg.body IntegrationNum1.rubi731r94Nondeg.result
      IntegrationNum1.rubi731r94Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r94Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, he2, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbe.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W4 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) (m + 1) = W5 at *
  generalize P.pow (f * t) m = W6 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz7 : a + b * z1 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz7
  grind

theorem rubi731r94Nondeg_holdsF_real : IntegrationNum1.rubi731r94Nondeg.HoldsF .real :=
  rubi731r94Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r94Nondeg_holdsF_complex : IntegrationNum1.rubi731r94Nondeg.HoldsF .complex :=
  rubi731r94Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #101: splitting into two integrals. -/
private theorem rubi731r101Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r101Nondeg.conditions
      IntegrationNum1.rubi731r101Nondeg.body IntegrationNum1.rubi731r101Nondeg.result
      IntegrationNum1.rubi731r101Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r101Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn Op1.arctanh (c * t) = z2 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi731r101Nondeg_holdsF_real : IntegrationNum1.rubi731r101Nondeg.HoldsF .real :=
  rubi731r101Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    real_ord

theorem rubi731r101Nondeg_holdsF_complex : IntegrationNum1.rubi731r101Nondeg.HoldsF .complex :=
  rubi731r101Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

/-- 7.3.1 #89: splitting into two integrals. -/
private theorem rubi731r89Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r89Nondeg.conditions
      IntegrationNum1.rubi731r89Nondeg.body IntegrationNum1.rubi731r89Nondeg.result
      IntegrationNum1.rubi731r89Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r89Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, hl1, hl2, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((((K.hasDerivAt_comp' (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd4.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => f * v) hd5.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbd.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 2 := by
    rw [K.pow_shift hbd0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp5 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W4 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W5 at *
  generalize P.pow (f * t) (m + (-1)) = W6 at *
  generalize P.pow (f * t) (m + (-2)) = W7 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W8 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi731r89Nondeg_holdsF_real : IntegrationNum1.rubi731r89Nondeg.HoldsF .real :=
  rubi731r89Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real real_ord

theorem rubi731r89Nondeg_holdsF_complex : IntegrationNum1.rubi731r89Nondeg.HoldsF .complex :=
  rubi731r89Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    complex_ord

/-- 7.3.1 #118: splitting into two integrals. -/
private theorem rubi731r118Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r118Nondeg.conditions
      IntegrationNum1.rubi731r118Nondeg.body IntegrationNum1.rubi731r118Nondeg.result
      IntegrationNum1.rubi731r118Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r118Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hi1, hl1, hl2, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbe.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd4.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hd2.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbe0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W4 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow t (m + (-1)) = W5 at *
  generalize P.pow t (m + 1) = W6 at *
  generalize P.pow t m = W7 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz7 : a + b * z1 = z7 at *
  generalize hw1 : m + 2 * q + 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz7
  grind

theorem rubi731r118Nondeg_holdsF_real : IntegrationNum1.rubi731r118Nondeg.HoldsF .real :=
  rubi731r118Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real real_ord

theorem rubi731r118Nondeg_holdsF_complex : IntegrationNum1.rubi731r118Nondeg.HoldsF .complex :=
  rubi731r118Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    complex_ord

/-- 7.3.1 #82: raising `p` by 2. -/
private theorem rubi731r82Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r82Nondeg.conditions
      IntegrationNum1.rubi731r82Nondeg.body IntegrationNum1.rubi731r82Nondeg.result
      IntegrationNum1.rubi731r82Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r82Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 2) :=
    hbc.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (((¬b = 0 ∧ ¬c = 0) ∧ ¬d = 0) ∧ ¬p + 1 = 0) ∧ ¬d + (-(c ^ 2 * d)) * x ^
    2 = 0 ∨ P.powDefined (b * c * d * (p + 1) * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (((¬b ^ 2 = 0 ∧ ¬(-(c ^ 2 * d)) = 0) ∧ ¬p + 1 = 0) ∧ ¬p + 2 = 0) ∧ ¬d +
    (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined (b ^ 2 * (-(c ^ 2 * d)) * (p + 1) * (p + 2) *
    (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hd2.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hd1.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 2) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 2 :=
    K.pow_shift hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 2) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W3 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz5
  grind

theorem rubi731r82Nondeg_holdsF_real : IntegrationNum1.rubi731r82Nondeg.HoldsF .real :=
  rubi731r82Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real real_ord

theorem rubi731r82Nondeg_holdsF_complex : IntegrationNum1.rubi731r82Nondeg.HoldsF .complex :=
  rubi731r82Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    complex_ord

omit [CharZero 𝕜] in
/-- 7.3.1 #21: splitting into two integrals. -/
private theorem rubi731r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r21Nondeg.conditions
      IntegrationNum1.rubi731r21Nondeg.body IntegrationNum1.rubi731r21Nondeg.result
      IntegrationNum1.rubi731r21Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, he1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi731r21Nondeg_holdsF_real : IntegrationNum1.rubi731r21Nondeg.HoldsF .real :=
  rubi731r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r21Nondeg_holdsF_complex : IntegrationNum1.rubi731r21Nondeg.HoldsF .complex :=
  rubi731r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.1 #172: rewriting as another integral. -/
private theorem rubi731r172Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi731r172Nondeg.conditions
      IntegrationNum1.rubi731r172Nondeg.body IntegrationNum1.rubi731r172Nondeg.result
      IntegrationNum1.rubi731r172Nondeg.integrals IntegrationNum1.rubi731r172Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r172Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.arctanh (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (ic.arctanh_nhds _ hbb.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.arctanh (c * x)) p :=
    (((chain (f := fun x => c * x) (ic.arctanh_at _ hbb.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds ((al.ne_zero _ _ hba.self_of_nhds) : P.pow t n ≠ 0))
      fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hba hbb hbc hbd hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) p = W1 at *
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2) ^ 2) = 1 + (-(c ^ 2 * W2 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi731r172Nondeg_holdsF_real : IntegrationNum1.rubi731r172Nondeg.HoldsF .real :=
  rubi731r172Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem rubi731r172Nondeg_holdsF_complex : IntegrationNum1.rubi731r172Nondeg.HoldsF .complex :=
  rubi731r172Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.1 #173: rewriting as another integral. -/
private theorem rubi731r173Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi731r173Nondeg.conditions
      IntegrationNum1.rubi731r173Nondeg.body IntegrationNum1.rubi731r173Nondeg.result
      IntegrationNum1.rubi731r173Nondeg.integrals IntegrationNum1.rubi731r173Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r173Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.arctanh ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) p :=
    (((chain (f := fun x => (c * x)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rubi731r173Nondeg_holdsF_real : IntegrationNum1.rubi731r173Nondeg.HoldsF .real :=
  rubi731r173Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem rubi731r173Nondeg_holdsF_complex : IntegrationNum1.rubi731r173Nondeg.HoldsF .complex :=
  rubi731r173Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.1 #7: raising `m` by 1 and lowering `p` by 1. -/
private theorem rubi731r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r7Nondeg.conditions
      IntegrationNum1.rubi731r7Nondeg.body IntegrationNum1.rubi731r7Nondeg.result
      IntegrationNum1.rubi731r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, -, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbi] with x hba hbb hbc hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi731r7Nondeg_holdsF_real : IntegrationNum1.rubi731r7Nondeg.HoldsF .real :=
  rubi731r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r7Nondeg_holdsF_complex : IntegrationNum1.rubi731r7Nondeg.HoldsF .complex :=
  rubi731r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #8: raising `m` by 1 and lowering `p` by 1. -/
private theorem rubi731r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r8Nondeg.conditions
      IntegrationNum1.rubi731r8Nondeg.body IntegrationNum1.rubi731r8Nondeg.result
      IntegrationNum1.rubi731r8Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, -, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_of_closed_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbd.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz6
  grind

theorem rubi731r8Nondeg_holdsF_real : IntegrationNum1.rubi731r8Nondeg.HoldsF .real :=
  rubi731r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r8Nondeg_holdsF_complex : IntegrationNum1.rubi731r8Nondeg.HoldsF .complex :=
  rubi731r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #31: splitting into two integrals. -/
private theorem rubi731r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r31Nondeg.conditions
      IntegrationNum1.rubi731r31Nondeg.body IntegrationNum1.rubi731r31Nondeg.result
      IntegrationNum1.rubi731r31Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r31Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd3.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 2 := by
    rw [K.pow_shift hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q /
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 := by
    rw [K.pow_shift hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = W3 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W4 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W5 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : 2 * q + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi731r31Nondeg_holdsF_real : IntegrationNum1.rubi731r31Nondeg.HoldsF .real :=
  rubi731r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    real_ord

theorem rubi731r31Nondeg_holdsF_complex : IntegrationNum1.rubi731r31Nondeg.HoldsF .complex :=
  rubi731r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

/-- 7.3.1 #51: splitting into two integrals. -/
private theorem rubi731r51Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi731r51Nondeg.conditions
      IntegrationNum1.rubi731r51Nondeg.body IntegrationNum1.rubi731r51Nondeg.result
      IntegrationNum1.rubi731r51Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi731r51Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hl1, hl2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd3.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 2 := by
    rw [K.pow_shift hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W4 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W5 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rubi731r51Nondeg_holdsF_real : IntegrationNum1.rubi731r51Nondeg.HoldsF .real :=
  rubi731r51Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real real_ord

theorem rubi731r51Nondeg_holdsF_complex : IntegrationNum1.rubi731r51Nondeg.HoldsF .complex :=
  rubi731r51Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    complex_ord

/-- 7.3.7 #1: rewriting as another integral. -/
private theorem rubi737r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec131.rubi737r1.conditions
      IntegrationRec131.rubi737r1.body IntegrationRec131.rubi737r1.result
      IntegrationRec131.rubi737r1.integrals := by
  intro env _ t hF
  simp [IntegrationRec131.rubi737r1, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    have hbaw := al.ne_zero _ _ hba
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (chain (f := fun v => a + b * P.pow v n)
    (ic.arctanh_at _ hbb.self_of_nhds) (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv
    ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize I.fn Op1.arctanh (a + b * P.pow t n) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : 1 + (-(a + b * W2) ^ 2) = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi737r1_holdsF_real : IntegrationRec131.rubi737r1.HoldsF .real :=
  rubi737r1_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem rubi737r1_holdsF_complex : IntegrationRec131.rubi737r1.HoldsF .complex :=
  rubi737r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

/-- 7.3.7 #3: splitting into two integrals. -/
private theorem rubi737r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (iv : InvValues I) :
    AntiderivRecHoldsF I P "x" IntegrationRec139.rubi737r3.conditions
      IntegrationRec139.rubi737r3.body IntegrationRec139.rubi737r3.result
      IntegrationRec139.rubi737r3.integrals := by
  intro env _ t hF
  simp [IntegrationRec139.rubi737r3, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + a + b * P.pow x n) := hbb.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + (a + b * P.pow x n) = 1 + a + b * P.pow x n by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -a + -(b * P.pow x n)) := hbb.mono fun x h => by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -(a + b * P.pow x n) = 1 + -a + -(b * P.pow x n) by ring] at h
  have hlc := (iv.arctanh_ln _ hbb.self_of_nhds).2.2
  have hld : 1 + (a + b * P.pow t n) = 1 + a + b * P.pow t n := by ring
  have hle : 1 + -(a + b * P.pow t n) = 1 + -a + -(b * P.pow t n) := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]
  ring

theorem rubi737r3_holdsF_real : IntegrationRec139.rubi737r3.HoldsF .real :=
  rubi737r3_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real InvValues.real

theorem rubi737r3_holdsF_complex : IntegrationRec139.rubi737r3.HoldsF .complex :=
  rubi737r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    InvValues.complex

/-- 7.3.7 #7: splitting into two integrals. -/
private theorem rubi737r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (iv : InvValues I) :
    AntiderivRecHoldsF I P "x" IntegrationRec149.rubi737r7.conditions
      IntegrationRec149.rubi737r7.body IntegrationRec149.rubi737r7.result
      IntegrationRec149.rubi737r7.integrals := by
  intro env _ t hF
  simp [IntegrationRec149.rubi737r7, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow f (c + d * x)) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow f (c + d * x)) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + a + b * P.pow f (c + d * x)) := hbb.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + (a + b * P.pow f (c + d * x)) = 1 + a + b * P.pow f (c + d * x) by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -a + -(b * P.pow f (c + d * x))) := hbb.mono fun x h =>
    by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -(a + b * P.pow f (c + d * x)) = 1 + -a + -(b * P.pow f (c + d * x)) by ring] at h
  have hlc := (iv.arctanh_ln _ hbb.self_of_nhds).2.2
  have hld : 1 + (a + b * P.pow f (c + d * t)) = 1 + a + b * P.pow f (c + d * t) := by ring
  have hle : 1 + -(a + b * P.pow f (c + d * t)) = 1 + -a + -(b * P.pow f (c + d * t)) := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]

theorem rubi737r7_holdsF_real : IntegrationRec149.rubi737r7.HoldsF .real :=
  rubi737r7_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real InvValues.real

theorem rubi737r7_holdsF_complex : IntegrationRec149.rubi737r7.HoldsF .complex :=
  rubi737r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    InvValues.complex

/-- 7.3.7 #9: splitting into two integrals. -/
private theorem rubi737r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (iv : InvValues I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec149.rubi737r9.conditions
      IntegrationRec149.rubi737r9.body IntegrationRec149.rubi737r9.result
      IntegrationRec149.rubi737r9.integrals := by
  intro env hcs t hF
  simp [IntegrationRec149.rubi737r9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow f (c + d * x)) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow f (c + d * x)) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + a + b * P.pow f (c + d * x)) := hbc.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + (a + b * P.pow f (c + d * x)) = 1 + a + b * P.pow f (c + d * x) by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -a + -(b * P.pow f (c + d * x))) := hbc.mono fun x h =>
    by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -(a + b * P.pow f (c + d * x)) = 1 + -a + -(b * P.pow f (c + d * x)) by ring] at h
  have hlc := (iv.arctanh_ln _ hbc.self_of_nhds).2.2
  have hld : 1 + (a + b * P.pow f (c + d * t)) = 1 + a + b * P.pow f (c + d * t) := by ring
  have hle : 1 + -(a + b * P.pow f (c + d * t)) = 1 + -a + -(b * P.pow f (c + d * t)) := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]
  ring

theorem rubi737r9_holdsF_real : IntegrationRec149.rubi737r9.HoldsF .real :=
  rubi737r9_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real InvValues.real OrdCalc.real

theorem rubi737r9_holdsF_complex : IntegrationRec149.rubi737r9.HoldsF .complex :=
  rubi737r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    InvValues.complex OrdCalc.complex

/-- 7.3.7 #23: rewriting as another integral. -/
private theorem rubi737r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec150.rubi737r23.conditions
      IntegrationRec150.rubi737r23.body IntegrationRec150.rubi737r23.result
      IntegrationRec150.rubi737r23.integrals := by
  intro env hcs t hF
  simp [IntegrationRec150.rubi737r23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, he2⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne hba.self_of_nhds (K.ne_of_closed_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne hbe.self_of_nhds (K.ne_of_closed_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((chain (f := fun v => a + c ^ 2 * v ^ 2) (ic.root _ hba.self_of_nhds hbbu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => d + e * v ^ 2) (ic.root _ hbe.self_of_nhds hbfu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbf0)).fun_mul
    h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbci h1
  generalize P.pow (I.fn Op1.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) m = W1 at *
  generalize I.fn Op1.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.root (d + e * t ^ 2) 2 = z3 at *
  have hfa1 : 1 + (-(c * t * z2⁻¹) ^ 2) = 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) = zW at *
  field_simp
  grind

theorem rubi737r23_holdsF_real : IntegrationRec150.rubi737r23.HoldsF .real :=
  rubi737r23_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi737r23_holdsF_complex : IntegrationRec150.rubi737r23.HoldsF .complex :=
  rubi737r23_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.7 #21: closed form. -/
private theorem rubi737r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi737r21Nondeg.conditions
      IntegrationNum1.rubi737r21Nondeg.body IntegrationNum1.rubi737r21Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi737r21Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne hba.self_of_nhds (K.ne_of_closed_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne hba.self_of_nhds (K.ne_of_closed_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.arctanh
    (c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)) (m + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp' (f := fun v => I.fn Op1.arctanh
    (c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)) hd1.self_of_nhds
    (chain (f := fun v => c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)
    (ic.arctanh_at _ hbc.self_of_nhds) (((hasDerivAt_id' t).const_mul _).fun_mul
    ((chain (f := fun v => a + c ^ 2 * v ^ 2) (ic.root _ hba.self_of_nhds hbfu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbb0)))).mul_const
    _).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) (m + 1) = P.pow
    (I.fn Op1.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) m *
    (I.fn Op1.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbci hd1 hp1
  generalize P.pow (I.fn Op1.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) (m + 1) = W1 at *
  generalize P.pow (I.fn Op1.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) m = W2 at *
  generalize I.fn Op1.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  have hfa1 : 1 + (-(c * t * z2⁻¹) ^ 2) = 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) = zW at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi737r21Nondeg_holdsF_real : IntegrationNum1.rubi737r21Nondeg.HoldsF .real :=
  rubi737r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi737r21Nondeg_holdsF_complex : IntegrationNum1.rubi737r21Nondeg.HoldsF .complex :=
  rubi737r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.7 #17: raising `m` by 1. -/
private theorem rubi737r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi737r17Nondeg.conditions
      IntegrationNum1.rubi737r17Nondeg.body IntegrationNum1.rubi737r17Nondeg.result
      IntegrationNum1.rubi737r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi737r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  subst he1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbcu0 := ic.radicand_ne hbb.self_of_nhds (K.ne_of_closed_neg_one hbc.self_of_nhds)
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => c * v *
    (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹) (ic.arctanh_at _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_mul ((chain (f := fun v => a + c ^ 2 * v ^ 2)
    (ic.root _ hbb.self_of_nhds hbcu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv hbc0)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbdi hd1 h1 hp1
  generalize I.fn Op1.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) m = W2 at *
  have hfa1 : 1 + (-(c * t * z2⁻¹) ^ 2) = 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi737r17Nondeg_holdsF_real : IntegrationNum1.rubi737r17Nondeg.HoldsF .real :=
  rubi737r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi737r17Nondeg_holdsF_complex : IntegrationNum1.rubi737r17Nondeg.HoldsF .complex :=
  rubi737r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.3 #1: rewriting as another integral. -/
private theorem rubi723r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec142.rubi723r1.conditions
      IntegrationRec142.rubi723r1.body IntegrationRec142.rubi723r1.result
      IntegrationRec142.rubi723r1.integrals := by
  intro env hcs t hF
  simp [IntegrationRec142.rubi723r1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1⟩ := hcs
  have hbcn := chc.mul_near ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne hbcr6.self_of_nhds (K.ne_of_closed_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_of_closed_neg_one hbcs6.self_of_nhds
  have hqe (x : 𝕜) : d1 * d2 + e1 * e2 * x ^ 2 = (d1 + e1 * x) * (d2 + e2 * x) := by
    linear_combination -x * he1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p = k := hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk
  have hqd : ∀ᶠ x in 𝓝 t, P.powDefined (d1 * d2 + e1 * e2 * x ^ 2) p :=
    (hba.and hbb).mono fun x ⟨h1, h2⟩ => by
      rw [hqe]
      exact K.defined_toInt (mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)) hi1
  have hqp : P.pow (d1 * d2 + e1 * e2 * t ^ 2) p = P.pow (d1 + e1 * t) p * P.pow (d2 + e2 * t) p :=
    by
    rw [hqe, hk, K.pow_int, K.pow_int, K.pow_int, mul_zpow]
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd
  rw [hqp]

theorem rubi723r1_holdsF_real : IntegrationRec142.rubi723r1.HoldsF .real :=
  rubi723r1_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

/-- 7.2.3 #4: closed form. -/
private theorem rubi723r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi723r4Nondeg.conditions
      IntegrationNum1.rubi723r4Nondeg.body IntegrationNum1.rubi723r4Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi723r4Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hban := chc.mul_near ic hba
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbdu0 := ic.radicand_ne hbc.self_of_nhds (K.ne_of_closed_neg_one hbd.self_of_nhds)
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hbar62 := ic.root_sq _ hbar6.self_of_nhds
  have hbas6u0 := ic.radicand_ne hbar6.self_of_nhds (K.ne_of_closed_neg_one hbas6.self_of_nhds)
  have hbas60 := K.ne_of_closed_neg_one hbas6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => 1 + c * v) (ic.root _ hbar6.self_of_nhds hbas6u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => -1 + c * v) (ic.root _ hbar4.self_of_nhds hbas4u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    ((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbdu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbd0)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas4u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n * (a + b * I.fn Op1.arccosh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbar4 hbas4 hbar6 hbas6 hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arccosh (c * t) = z2 at *
  generalize I.root (-1 + c * t) 2 = z3 at *
  generalize I.root (1 + c * t) 2 = z4 at *
  generalize hz2 : a + b * z2 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi723r4Nondeg_holdsF_real : IntegrationNum1.rubi723r4Nondeg.HoldsF .real :=
  rubi723r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

/-- 7.2.3 #5: closed form. -/
private theorem rubi723r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi723r5Nondeg.conditions
      IntegrationNum1.rubi723r5Nondeg.body IntegrationNum1.rubi723r5Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi723r5Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, he2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  subst he2
  have hban := chc.mul_near ic hba
  have hbar7 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas7 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar9 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas9 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨hbea0, hbeb0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbar72 := ic.root_sq _ hbar7.self_of_nhds
  have hbas7u0 := ic.radicand_ne hbar7.self_of_nhds (K.ne_of_closed_neg_one hbas7.self_of_nhds)
  have hbas70 := K.ne_of_closed_neg_one hbas7.self_of_nhds
  have hbar92 := ic.root_sq _ hbar9.self_of_nhds
  have hbas9u0 := ic.radicand_ne hbar9.self_of_nhds (K.ne_of_closed_neg_one hbas9.self_of_nhds)
  have hbas90 := K.ne_of_closed_neg_one hbas9.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (d1 + (c * d1) * x) 2 = 0 ∨ P.powDefined
    (I.root (d1 + c * d1 * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar7, hbas7, hbar9, hbas9] with x hba hbb hbc hbd hbe
      hbar7 hbas7 hbar9 hbas9
    have hbb0 := K.ne_zero _ _ hbb
    have hbe0 := hbe.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbas70 := K.ne_of_closed_neg_one hbas7
    have hbas90 := K.ne_of_closed_neg_one hbas9
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬I.root (d2 + (-(c * d2)) * x) 2 = 0 ∨ P.powDefined
    (I.root (d2 + (-(c * d2)) * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar7, hbas7, hbar9, hbas9] with x hba hbb hbc hbd hbe
      hbar7 hbas7 hbar9 hbas9
    have hbb0 := K.ne_zero _ _ hbb
    have hbe0 := hbe.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbas70 := K.ne_of_closed_neg_one hbas7
    have hbas90 := K.ne_of_closed_neg_one hbas9
    exact Or.inl (by grind)
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => 1 + c * v) (ic.root _ hbar9.self_of_nhds hbas9u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => d1 + c * d1 * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_inv hbea0)).const_mul _).fun_mul
    ((chain (f := fun v => -1 + c * v) (ic.root _ hbar7.self_of_nhds hbas7u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => d2 + (-(c * d2)) * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_inv hbeb0))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas7u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n * (a + b * I.fn Op1.arccosh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar7 hbas7 hbar9 hbas9 hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.root (d2 + (-(c * d2)) * t) 2 = z1 at *
  generalize I.root (d1 + c * d1 * t) 2 = z2 at *
  generalize I.fn Op1.arccosh (c * t) = z3 at *
  generalize I.root (-1 + c * t) 2 = z4 at *
  generalize I.root (1 + c * t) 2 = z5 at *
  generalize hz2 : a + b * z3 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi723r5Nondeg_holdsF_real : IntegrationNum1.rubi723r5Nondeg.HoldsF .real :=
  rubi723r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

omit [CharZero 𝕜] in
/-- 7.2.4 #1: rewriting as another integral. -/
private theorem rubi724r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec142.rubi724r1.conditions
      IntegrationRec142.rubi724r1.body IntegrationRec142.rubi724r1.result
      IntegrationRec142.rubi724r1.integrals := by
  intro env hcs t hF
  simp [IntegrationRec142.rubi724r1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1⟩ := hcs
  have hbdn := chc.mul_near ic hbd
  have hbdr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbdn.1.mono fun _ h => h.1
  have hbds5 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbdn.2.mono fun _ h => Or.inl h.1
  have hbdr7 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbdn.1.mono fun _ h => h.2
  have hbds7 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbdn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdr52 := ic.root_sq _ hbdr5.self_of_nhds
  have hbds5u0 := ic.radicand_ne hbdr5.self_of_nhds (K.ne_of_closed_neg_one hbds5.self_of_nhds)
  have hbds50 := K.ne_of_closed_neg_one hbds5.self_of_nhds
  have hbdr72 := ic.root_sq _ hbdr7.self_of_nhds
  have hbds7u0 := ic.radicand_ne hbdr7.self_of_nhds (K.ne_of_closed_neg_one hbds7.self_of_nhds)
  have hbds70 := K.ne_of_closed_neg_one hbds7.self_of_nhds
  have hqe (x : 𝕜) : d1 * d2 + e1 * e2 * x ^ 2 = (d1 + e1 * x) * (d2 + e2 * x) := by
    linear_combination -x * he1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p = k := hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk
  have hqd : ∀ᶠ x in 𝓝 t, P.powDefined (d1 * d2 + e1 * e2 * x ^ 2) p :=
    (hbb.and hbc).mono fun x ⟨h1, h2⟩ => by
      rw [hqe]
      exact K.defined_toInt (mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)) hi1
  have hqp : P.pow (d1 * d2 + e1 * e2 * t ^ 2) p = P.pow (d1 + e1 * t) p * P.pow (d2 + e2 * t) p :=
    by
    rw [hqe, hk, K.pow_int, K.pow_int, K.pow_int, mul_zpow]
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd
  rw [hqp]
  ring

theorem rubi724r1_holdsF_real : IntegrationRec142.rubi724r1.HoldsF .real :=
  rubi724r1_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

/-- 7.2.4 #42: raising `m` by 1. -/
private theorem rubi724r42Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi724r42Nondeg.conditions
      IntegrationNum1.rubi724r42Nondeg.body IntegrationNum1.rubi724r42Nondeg.result
      IntegrationNum1.rubi724r42Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi724r42Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hcs
  have hbbn := chc.mul_near ic hbb
  have hbbr2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbr22 := ic.root_sq _ hbbr2.self_of_nhds
  have hbbs2u0 := ic.radicand_ne hbbr2.self_of_nhds (K.ne_of_closed_neg_one hbbs2.self_of_nhds)
  have hbbs20 := K.ne_of_closed_neg_one hbbs2.self_of_nhds
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne hbbr4.self_of_nhds (K.ne_of_closed_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_of_closed_neg_one hbbs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 3) :=
    hba.mono fun x h => K.defined_of_eq (3) h (by push_cast; ring)
  have hg1 : ¬(f) ^ 3 = 0 := by grind
  have hg2 : ¬m + 3 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr2, hbbs2, hbbr4, hbbs4] with x hba hbb hbbr2 hbbs2 hbbr4 hbbs4
    have hba0 := K.ne_zero _ _ hba
    have hbbs20 := K.ne_of_closed_neg_one hbbs2
    have hbbs40 := K.ne_of_closed_neg_one hbbs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 3) = P.pow (f * t) m * (f * t) ^ 3 :=
    K.pow_shift hba0 _ _ 3 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbbr2 hbbs2 hbbr4 hbbs4 hd1 hd2 h1 hp1 hp2
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W1 at *
  generalize P.pow (f * t) (m + 3) = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : c ^ 2 * d + e = w1 at *
  generalize hw2 : m + 1 = w2 at *
  generalize hw3 : m + 3 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rubi724r42Nondeg_holdsF_real : IntegrationNum1.rubi724r42Nondeg.HoldsF .real :=
  rubi724r42Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

/-- 7.2.4 #43: raising `p` by 1. -/
private theorem rubi724r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi724r43Nondeg.conditions
      IntegrationNum1.rubi724r43Nondeg.body IntegrationNum1.rubi724r43Nondeg.result
      IntegrationNum1.rubi724r43Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi724r43Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hbbn := chc.mul_near ic hbb
  have hbbr2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbr22 := ic.root_sq _ hbbr2.self_of_nhds
  have hbbs2u0 := ic.radicand_ne hbbr2.self_of_nhds (K.ne_of_closed_neg_one hbbs2.self_of_nhds)
  have hbbs20 := K.ne_of_closed_neg_one hbbs2.self_of_nhds
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne hbbr4.self_of_nhds (K.ne_of_closed_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_of_closed_neg_one hbbs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr2, hbbs2, hbbr4, hbbs4] with x hba hbb hbbr2 hbbs2 hbbr4 hbbs4
    have hba0 := K.ne_zero _ _ hba
    have hbbs20 := K.ne_of_closed_neg_one hbbs2
    have hbbs40 := K.ne_of_closed_neg_one hbbs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (p + 1) = P.pow (d + e * t ^ 2) p * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbr2 hbbs2 hbbr4 hbbs4 hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (p + 1) = W1 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi724r43Nondeg_holdsF_real : IntegrationNum1.rubi724r43Nondeg.HoldsF .real :=
  rubi724r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

/-- 7.2.4 #3: lowering `n` by 1. -/
private theorem c724r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (rp : RootPow I P) (rm : RootMul I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationCorrected.c724r3.conditions
      IntegrationCorrected.c724r3.body IntegrationCorrected.c724r3.result
      IntegrationCorrected.c724r3.integrals := by
  intro env hcs t hF
  simp [IntegrationCorrected.c724r3, Next2Hyper.Corrected.rubi724r3Nondeg,
    IntegrationNum1.rubi724r3Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := chc.mul_near ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hbw7 : ∀ᶠ x in 𝓝 t, P.powDefined (-1 + c * x) p :=
    (hbbr3.and hbbs3).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne h1 (K.ne_of_closed_neg_one h2))
  have hbw70 := K.ne_zero _ _ hbw7.self_of_nhds
  have hbw8 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c * x) p :=
    (hbbr5.and hbbs5).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne h1 (K.ne_of_closed_neg_one h2))
  have hbw80 := K.ne_zero _ _ hbw8.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hrm : P.powDefined (-d) p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow (-d) p * (P.pow (-1 + c * t) p * P.pow (1 + c * t) p) := by
    have h := hba.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = -d * ((-1 + c * t) * (1 + c * t)) by ring] at h ⊢
    exact rm.mul2 _ _ _ _ hbbr3.self_of_nhds
      (ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds))
      hbbr5.self_of_nhds
      (ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)) h
  have hme := hrm.1
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n / (a + b * I.fn Op1.arccosh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  simp only [hrm.2]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hbw7 hbw8 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize P.pow (-1 + c * t) p = W5 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (1 + c * t) p = W6 at *
  generalize P.pow (-d) p = W7 at *
  generalize hz1 : d + (-(c ^ 2 * d)) * t ^ 2 = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz8 : -1 + c * t = z8 at *
  generalize hz9 : 1 + c * t = z9 at *
  generalize hz10 : -d = z10 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz8 hz9 hz10
  have hsq : d + (-(c ^ 2 * d)) * t ^ 2 = -(d * (z2 ^ 2 * z3 ^ 2)) := by
    rw [hbbr32, hbbr52]
    ring
  have hd0 : d ≠ 0 := by grind
  rw [hsq]
  field_simp
  ring

theorem c724r3_holdsF_real : IntegrationCorrected.c724r3.HoldsF .real :=
  c724r3_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real RootPow.real
    RootMul.real OrdCalc.real

/-- 7.2.4 #4: lowering `n` by 1. -/
private theorem c724r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (rp : RootPow I P) (rm : RootMul I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationCorrected.c724r4.conditions
      IntegrationCorrected.c724r4.body IntegrationCorrected.c724r4.result
      IntegrationCorrected.c724r4.integrals := by
  intro env hcs t hF
  simp [IntegrationCorrected.c724r4, Next2Hyper.Corrected.rubi724r4Nondeg,
    IntegrationNum1.rubi724r4Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  subst he2
  have ho1n := oc.ne _ _ ho1
  have hbcn := chc.mul_near ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne hbcr6.self_of_nhds (K.ne_of_closed_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_of_closed_neg_one hbcs6.self_of_nhds
  have hbw8 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c * x) p :=
    (hbcr6.and hbcs6).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne h1 (K.ne_of_closed_neg_one h2))
  have hbw80 := K.ne_zero _ _ hbw8.self_of_nhds
  have hbw9 : ∀ᶠ x in 𝓝 t, P.powDefined (-1 + c * x) p :=
    (hbcr4.and hbcs4).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne h1 (K.ne_of_closed_neg_one h2))
  have hbw90 := K.ne_zero _ _ hbw9.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d1 + c * d1 * x) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d2 + (-(c * d2)) * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hrm1 : P.powDefined d1 p ∧
      P.pow (d1 + c * d1 * t) p =
        P.pow d1 p * P.pow (1 + c * t) p := by
    have h := hba.self_of_nhds
    rw [show d1 + c * d1 * t = d1 * (1 + c * t) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr6.self_of_nhds
      (ic.radicand_ne hbcr6.self_of_nhds (K.ne_of_closed_neg_one hbcs6.self_of_nhds)) h
  have hme1 := hrm1.1
  have hrm2 : P.powDefined (-d2) p ∧
      P.pow (d2 + (-(c * d2)) * t) p =
        P.pow (-d2) p * P.pow (-1 + c * t) p := by
    have h := hbb.self_of_nhds
    rw [show d2 + (-(c * d2)) * t = -d2 * (-1 + c * t) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)) h
  have hme2 := hrm2.1
  have hg1 : ¬(c * d1) = 0 := by grind
  have hg2 : ¬(-(c * d2)) = 0 := by grind
  have hg3 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d1 + c * d1 * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d2 + (-(c * d2)) * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hbd.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hbc.self_of_nhds hbcs4u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n / (a + b * I.fn Op1.arccosh (c * t)) ^ 1 := by
    rw [K.pow_shift hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d2 + (-(c * d2)) * t) (p + 1) = P.pow (d2 + (-(c * d2)) * t) p *
    (d2 + (-(c * d2)) * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d1 + c * d1 * t) (p + 1) = P.pow (d1 + c * d1 * t) p * (d1 + c * d1 * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  simp only [hrm1.2]
  simp only [hrm2.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 hbw8 hbw9 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize P.pow (d2 + (-(c * d2)) * t) (p + 1) = W3 at *
  generalize P.pow (d1 + c * d1 * t) (p + 1) = W4 at *
  generalize P.pow (d2 + (-(c * d2)) * t) p = W5 at *
  generalize P.pow (d1 + c * d1 * t) p = W6 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize P.pow (-1 + c * t) p = W7 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (1 + c * t) p = W8 at *
  generalize P.pow (-d2) p = W9 at *
  generalize P.pow d1 p = W10 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  have hd1' : d1 ≠ 0 := by grind
  have hd2' : d2 ≠ 0 := by grind
  have hs1 : 1 + (-(c * t)) ≠ 0 := fun h => hbcs4u0 (by linear_combination -h)
  field_simp
  grind

theorem c724r4_holdsF_real : IntegrationCorrected.c724r4.HoldsF .real :=
  c724r4_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real RootPow.real
    RootMul.real OrdCalc.real

/-- 7.2.4 #6: raising `m` by 1 and lowering `n` by 1. -/
private theorem c724r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (rp : RootPow I P) (rm : RootMul I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationCorrected.c724r6.conditions
      IntegrationCorrected.c724r6.body IntegrationCorrected.c724r6.result
      IntegrationCorrected.c724r6.integrals := by
  intro env hcs t hF
  simp [IntegrationCorrected.c724r6, Next2Hyper.Corrected.rubi724r6Nondeg,
    IntegrationNum1.rubi724r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, he2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbcn := chc.mul_near ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne hbcr6.self_of_nhds (K.ne_of_closed_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_of_closed_neg_one hbcs6.self_of_nhds
  have hbw8 : ∀ᶠ x in 𝓝 t, P.powDefined (-1 + c * x) p :=
    (hbcr4.and hbcs4).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne h1 (K.ne_of_closed_neg_one h2))
  have hbw80 := K.ne_zero _ _ hbw8.self_of_nhds
  have hbw9 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c * x) p :=
    (hbcr6.and hbcs6).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne h1 (K.ne_of_closed_neg_one h2))
  have hbw90 := K.ne_zero _ _ hbw9.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hrm : P.powDefined (-d) p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow (-d) p * (P.pow (-1 + c * t) p * P.pow (1 + c * t) p) := by
    have h := hbb.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = -d * ((-1 + c * t) * (1 + c * t)) by ring] at h ⊢
    exact rm.mul2 _ _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds))
      hbcr6.self_of_nhds
      (ic.radicand_ne hbcr6.self_of_nhds (K.ne_of_closed_neg_one hbcs6.self_of_nhds)) h
  have hme := hrm.1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hbd.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hbc.self_of_nhds hbcs4u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n / (a + b * I.fn Op1.arccosh (c * t)) ^ 1 := by
    rw [K.pow_shift hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  simp only [hrm.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 hbw8 hbw9 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W5 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize P.pow (-1 + c * t) p = W6 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (1 + c * t) p = W7 at *
  generalize P.pow (f * t) m = W8 at *
  generalize P.pow (-d) p = W9 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + (-(c ^ 2 * d)) * t ^ 2 = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  generalize hz9 : -1 + c * t = z9 at *
  generalize hz10 : 1 + c * t = z10 at *
  generalize hz11 : -d = z11 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4 hz9 hz10 hz11
  grind

theorem c724r6_holdsF_real : IntegrationCorrected.c724r6.HoldsF .real :=
  c724r6_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real RootPow.real
    RootMul.real OrdCalc.real

/-- 7.2.4 #19: splitting into two integrals. -/
private theorem c724r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (rp : RootPow I P) (rm : RootMul I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationCorrected.c724r19.conditions
      IntegrationCorrected.c724r19.body IntegrationCorrected.c724r19.result
      IntegrationCorrected.c724r19.integrals := by
  intro env hcs t hF
  simp [IntegrationCorrected.c724r19, Next2Hyper.Corrected.rubi724r19Nondeg,
    IntegrationNum1.rubi724r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, he2, ho1, hi1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  subst he1
  subst he2
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbdn := chc.mul_near ic hbd
  have hbdr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbdn.1.mono fun _ h => h.1
  have hbds5 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbdn.2.mono fun _ h => Or.inl h.1
  have hbdr7 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbdn.1.mono fun _ h => h.2
  have hbds7 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbdn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdr52 := ic.root_sq _ hbdr5.self_of_nhds
  have hbds5u0 := ic.radicand_ne hbdr5.self_of_nhds (K.ne_of_closed_neg_one hbds5.self_of_nhds)
  have hbds50 := K.ne_of_closed_neg_one hbds5.self_of_nhds
  have hbdr72 := ic.root_sq _ hbdr7.self_of_nhds
  have hbds7u0 := ic.radicand_ne hbdr7.self_of_nhds (K.ne_of_closed_neg_one hbds7.self_of_nhds)
  have hbds70 := K.ne_of_closed_neg_one hbds7.self_of_nhds
  have hbw9 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c * x) p :=
    (hbdr7.and hbds7).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne h1 (K.ne_of_closed_neg_one h2))
  have hbw90 := K.ne_zero _ _ hbw9.self_of_nhds
  have hbw10 : ∀ᶠ x in 𝓝 t, P.powDefined (-1 + c * x) p :=
    (hbdr5.and hbds5).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne h1 (K.ne_of_closed_neg_one h2))
  have hbw100 := K.ne_zero _ _ hbw10.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (d1 + c * d1 * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (d2 + (-(c * d2)) * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hrm1 : P.powDefined d1 p ∧
      P.pow (d1 + c * d1 * t) p =
        P.pow d1 p * P.pow (1 + c * t) p := by
    have h := hbb.self_of_nhds
    rw [show d1 + c * d1 * t = d1 * (1 + c * t) by ring] at h ⊢
    exact rm.mul _ _ _ hbdr7.self_of_nhds
      (ic.radicand_ne hbdr7.self_of_nhds (K.ne_of_closed_neg_one hbds7.self_of_nhds)) h
  have hme1 := hrm1.1
  have hrm2 : P.powDefined (-d2) p ∧
      P.pow (d2 + (-(c * d2)) * t) p =
        P.pow (-d2) p * P.pow (-1 + c * t) p := by
    have h := hbc.self_of_nhds
    rw [show d2 + (-(c * d2)) * t = -d2 * (-1 + c * t) by ring] at h ⊢
    exact rm.mul _ _ _ hbdr5.self_of_nhds
      (ic.radicand_ne hbdr5.self_of_nhds (K.ne_of_closed_neg_one hbds5.self_of_nhds)) h
  have hme2 := hrm2.1
  have hg1 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => d1 + c * d1 * v)
    hd4.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d2 + (-(c * d2)) * v) hd5.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hbe.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hbd.self_of_nhds hbds5u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n / (a + b * I.fn Op1.arccosh (c * t)) ^ 1 := by
    rw [K.pow_shift hbe0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d2 + (-(c * d2)) * t) (p + 1) = P.pow (d2 + (-(c * d2)) * t) p *
    (d2 + (-(c * d2)) * t) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d1 + c * d1 * t) (p + 1) = P.pow (d1 + c * d1 * t) p * (d1 + c * d1 * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp5 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4, hp5]
  simp only [hrm1.2]
  simp only [hrm2.2]
  clear hba hbb hbc hbd hbe hbdr5 hbds5 hbdr7 hbds7 hbw9 hbw10 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2
    hp3 hp4 hp5
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize P.pow (d2 + (-(c * d2)) * t) (p + 1) = W3 at *
  generalize P.pow (d1 + c * d1 * t) (p + 1) = W4 at *
  generalize P.pow (d2 + (-(c * d2)) * t) p = W5 at *
  generalize P.pow (d1 + c * d1 * t) p = W6 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W7 at *
  generalize P.pow (f * t) (m + 2) = W8 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize P.pow (-1 + c * t) p = W9 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (1 + c * t) p = W10 at *
  generalize P.pow (f * t) m = W11 at *
  generalize P.pow (-d2) p = W12 at *
  generalize P.pow d1 p = W13 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d1 + c * d1 * t = z2 at *
  generalize hz3 : d2 + (-(c * d2)) * t = z3 at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hz10 : 1 + c * t = z10 at *
  generalize hz11 : -1 + c * t = z11 at *
  generalize hz13 : -d2 = z13 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3 hz5 hz10 hz11 hz13
  grind

theorem c724r19_holdsF_real : IntegrationCorrected.c724r19.HoldsF .real :=
  c724r19_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real RootPow.real
    RootMul.real OrdCalc.real real_ord

omit [CharZero 𝕜] in
/-- 7.1.1 #1: lowering `n` by 1. -/
private theorem rubi711r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec152.rubi711r1.conditions
      IntegrationRec152.rubi711r1.body IntegrationRec152.rubi711r1.result
      IntegrationRec152.rubi711r1.integrals := by
  intro env hcs t hF
  simp [IntegrationRec152.rubi711r1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have ho1 := hcs
  have ho1n := oc.ne _ _ ho1
  have hban := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hba (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2] with x hba hbb hbar2 hbas2
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_of_closed_neg_one hbas2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hbb.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hba.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n / (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi711r1_holdsF_real : IntegrationRec152.rubi711r1.HoldsF .real :=
  rubi711r1_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi711r1_holdsF_complex : IntegrationRec152.rubi711r1.HoldsF .complex :=
  rubi711r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex OrdCalc.complex

/-- 7.1.1 #2: raising `n` by 1. -/
private theorem rubi711r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi711r2Nondeg.conditions
      IntegrationNum1.rubi711r2Nondeg.body IntegrationNum1.rubi711r2Nondeg.result
      IntegrationNum1.rubi711r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi711r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hban := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hba (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2] with x hba hbb hbar2 hbas2
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_of_closed_neg_one hbas2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbar2.self_of_nhds hbas2u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hba.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n * (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi711r2Nondeg_holdsF_real : IntegrationNum1.rubi711r2Nondeg.HoldsF .real :=
  rubi711r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real real_ord

theorem rubi711r2Nondeg_holdsF_complex : IntegrationNum1.rubi711r2Nondeg.HoldsF .complex :=
  rubi711r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    complex_ord

/-- 7.1.1 #3: rewriting as another integral. -/
private theorem rubi711r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (iv : InvValues I) (fc : FunCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi711r3Nondeg.conditions
      IntegrationNum1.rubi711r3Nondeg.body IntegrationNum1.rubi711r3Nondeg.result
      IntegrationNum1.rubi711r3Nondeg.integrals IntegrationNum1.rubi711r3Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi711r3Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hban := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hba (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hti1 : I.fn Op1.cosh (-(a * b⁻¹) + (a + b * I.fn Op1.arcsinh (c * t)) * b⁻¹) = I.root
    (1 + (c * t) ^ 2) 2 := by
    rw [show -(a * b⁻¹) + (a + b * I.fn Op1.arcsinh (c * t)) * b⁻¹ = I.fn Op1.arcsinh (c * t) by
      grind]
    exact (iv.cosh_arcsinh _ hba.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arcsinh (c * t)), P.powDefined x n :=
    K.defined_nhds _ _ hbb.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arcsinh (c * t)), I.fnDefined Op1.cosh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) h1
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + (c * t) ^ 2) hba.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).const_mul
    _).congr_deriv ?_
  simp only [hti1]
  clear hu1 hu2 hba hbb hbar2 hbas2 h1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp

theorem rubi711r3Nondeg_holdsF_real : IntegrationNum1.rubi711r3Nondeg.HoldsF .real :=
  rubi711r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real InvValues.real
    FunCalc.real

theorem rubi711r3Nondeg_holdsF_complex : IntegrationNum1.rubi711r3Nondeg.HoldsF .complex :=
  rubi711r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    InvValues.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.1 #1: lowering `n` by 1. -/
private theorem rubi721r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec152.rubi721r1.conditions
      IntegrationRec152.rubi721r1.body IntegrationRec152.rubi721r1.result
      IntegrationRec152.rubi721r1.integrals := by
  intro env hcs t hF
  simp [IntegrationRec152.rubi721r1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have ho1 := hcs
  have ho1n := oc.ne _ _ ho1
  have hban := chc.mul_near ic hba
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2, hbar4, hbas4] with x hba hbb hbar2 hbas2 hbar4 hbas4
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_of_closed_neg_one hbas2
    have hbas40 := K.ne_of_closed_neg_one hbas4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hbb.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n / (a + b * I.fn Op1.arccosh (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hbar4 hbas4 hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz2 : a + b * z1 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi721r1_holdsF_real : IntegrationRec152.rubi721r1.HoldsF .real :=
  rubi721r1_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real OrdCalc.real

/-- 7.2.1 #2: raising `n` by 1. -/
private theorem rubi721r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi721r2Nondeg.conditions
      IntegrationNum1.rubi721r2Nondeg.body IntegrationNum1.rubi721r2Nondeg.result
      IntegrationNum1.rubi721r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi721r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hban := chc.mul_near ic hba
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2, hbar4, hbas4] with x hba hbb hbar2 hbas2 hbar4 hbas4
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_of_closed_neg_one hbas2
    have hbas40 := K.ne_of_closed_neg_one hbas4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => 1 + c * v) (ic.root _ hbar4.self_of_nhds hbas4u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => -1 + c * v) (ic.root _ hbar2.self_of_nhds hbas2u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n * (a + b * I.fn Op1.arccosh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hbar4 hbas4 hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi721r2Nondeg_holdsF_real : IntegrationNum1.rubi721r2Nondeg.HoldsF .real :=
  rubi721r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real
    real_ord

/-- 7.2.1 #3: rewriting as another integral. -/
private theorem rubi721r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (cv : CoshValues I) (fc : FunCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi721r3Nondeg.conditions
      IntegrationNum1.rubi721r3Nondeg.body IntegrationNum1.rubi721r3Nondeg.result
      IntegrationNum1.rubi721r3Nondeg.integrals IntegrationNum1.rubi721r3Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi721r3Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hban := chc.mul_near ic hba
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hti1 : I.fn Op1.sinh (-(a * b⁻¹) + (a + b * I.fn Op1.arccosh (c * t)) * b⁻¹) = I.root
    (-1 + c * t) 2 * I.root (1 + c * t) 2 := by
    rw [show -(a * b⁻¹) + (a + b * I.fn Op1.arccosh (c * t)) * b⁻¹ = I.fn Op1.arccosh (c * t) by
      grind]
    exact cv.sinh_arccosh _ hba.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arccosh (c * t)), P.powDefined x n :=
    K.defined_nhds _ _ hbb.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arccosh (c * t)), I.fnDefined Op1.sinh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => a + b * I.fn Op1.arccosh (c * v)) h1
    (((chain (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).const_mul _).congr_deriv ?_
  simp only [hti1]
  clear hu1 hu2 hba hbb hbar2 hbas2 hbar4 hbas4 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz2 : a + b * z1 = z2 at *
  field_simp

theorem rubi721r3Nondeg_holdsF_real : IntegrationNum1.rubi721r3Nondeg.HoldsF .real :=
  rubi721r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real
    CoshValues.real FunCalc.real

omit [CharZero 𝕜] in
/-- 7.1.2 #3: raising `m` by 1 and lowering `n` by 1. -/
private theorem rubi712r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (op : OrdPos I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec152.rubi712r3.conditions
      IntegrationRec152.rubi712r3.body IntegrationRec152.rubi712r3.result
      IntegrationRec152.rubi712r3.integrals := by
  intro env hcs t hF
  simp [IntegrationRec152.rubi712r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbbn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by exact op.add_one_ne _ ho1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n / (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi712r3_holdsF_real : IntegrationRec152.rubi712r3.HoldsF .real :=
  rubi712r3_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdPos.real OrdCalc.real

theorem rubi712r3_holdsF_complex : IntegrationRec152.rubi712r3.HoldsF .complex :=
  rubi712r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex OrdPos.complex
    OrdCalc.complex

/-- 7.1.2 #6: rewriting as another integral. -/
private theorem rubi712r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (iv : InvValues I) (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi712r6Nondeg.conditions
      IntegrationNum1.rubi712r6Nondeg.body IntegrationNum1.rubi712r6Nondeg.result
      IntegrationNum1.rubi712r6Nondeg.integrals IntegrationNum1.rubi712r6Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi712r6Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hpc3, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hpc30 := K.ne_zero _ _ hpc3
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne hbbr4.self_of_nhds (K.ne_of_closed_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_of_closed_neg_one hbbs4.self_of_nhds
  have hbi : P.powDefined (c * t) m :=
    K.defined_toInt (by grind) hi1
  have hbi0 := K.ne_zero _ _ hbi
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 c :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base c t m hmi hbi hba.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hme1 : P.powDefined c (m + 1) := K.defined_of_eq (1) hme (by push_cast; ring)
  have hti1 : I.fn Op1.sinh (-(a * b⁻¹) + (a + b * I.fn Op1.arcsinh (c * t)) * b⁻¹) = c * t := by
    rw [show -(a * b⁻¹) + (a + b * I.fn Op1.arcsinh (c * t)) * b⁻¹ = I.fn Op1.arcsinh (c * t) by
      grind]
    exact iv.sinh_arcsinh _ hbb.self_of_nhds
  have hti2 : I.fn Op1.cosh (-(a * b⁻¹) + (a + b * I.fn Op1.arcsinh (c * t)) * b⁻¹) = I.root
    (1 + (c * t) ^ 2) 2 := by
    rw [show -(a * b⁻¹) + (a + b * I.fn Op1.arcsinh (c * t)) * b⁻¹ = I.fn Op1.arcsinh (c * t) by
      grind]
    exact (iv.cosh_arcsinh _ hbb.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arcsinh (c * t)), P.powDefined x n :=
    K.defined_nhds _ _ hbc.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arcsinh (c * t)), I.fnDefined Op1.sinh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hu3 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arcsinh (c * t)), P.powDefined
    (I.fn Op1.sinh (-(a * b⁻¹) + x * b⁻¹)) m :=
    (chain (f := fun x => -(a * b⁻¹) + x * b⁻¹) (fc.sinh _)
      (((hasDerivAt_id' (a + b * I.fn Op1.arcsinh (c * t))).mul_const _).const_add
      _)).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (I.fn Op1.sinh (-(a * b⁻¹) + (a + b * I.fn Op1.arcsinh (c * t)) * b⁻¹)) m
      rw [hti1]
      exact hbi))
  have hu4 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arcsinh (c * t)), I.fnDefined Op1.cosh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) h1
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + (c * t) ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).const_mul
    _).congr_deriv ?_
  simp only [hti1, hti2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_shift hme0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  simp only [hmp]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbbr4 hbbs4 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow c (m + 1) = W2 at *
  generalize P.pow (c * t) m = W3 at *
  generalize P.pow c m = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z2 = z3 at *
  have hbi_c : c ≠ 0 := by
    rintro rfl
    simp at hbi0
  have hbi_t : t ≠ 0 := by
    rintro rfl
    simp at hbi0
  field_simp

theorem rubi712r6Nondeg_holdsF_real : IntegrationNum1.rubi712r6Nondeg.HoldsF .real :=
  rubi712r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real InvValues.real
    FunCalc.real PowerAlg.real OrdCalc.real

theorem rubi712r6Nondeg_holdsF_complex : IntegrationNum1.rubi712r6Nondeg.HoldsF .complex :=
  rubi712r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    InvValues.complex FunCalc.complex PowerAlg.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.2 #2: raising `m` by 1 and lowering `n` by 1. -/
private theorem rubi712r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi712r2Nondeg.conditions
      IntegrationNum1.rubi712r2Nondeg.body IntegrationNum1.rubi712r2Nondeg.result
      IntegrationNum1.rubi712r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi712r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n / (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi712r2Nondeg_holdsF_real : IntegrationNum1.rubi712r2Nondeg.HoldsF .real :=
  rubi712r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi712r2Nondeg_holdsF_complex : IntegrationNum1.rubi712r2Nondeg.HoldsF .complex :=
  rubi712r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.1.2 #5: splitting into two integrals. -/
private theorem rubi712r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi712r5Nondeg.conditions
      IntegrationNum1.rubi712r5Nondeg.body IntegrationNum1.rubi712r5Nondeg.result
      IntegrationNum1.rubi712r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi712r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hd2.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n * (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi712r5Nondeg_holdsF_real : IntegrationNum1.rubi712r5Nondeg.HoldsF .real :=
  rubi712r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    real_ordb

theorem rubi712r5Nondeg_holdsF_complex : IntegrationNum1.rubi712r5Nondeg.HoldsF .complex :=
  rubi712r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ordb

omit [CharZero 𝕜] in
/-- 7.2.2 #3: raising `m` by 1 and lowering `n` by 1. -/
private theorem rubi722r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (op : OrdPos I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec152.rubi722r3.conditions
      IntegrationRec152.rubi722r3.body IntegrationRec152.rubi722r3.result
      IntegrationRec152.rubi722r3.integrals := by
  intro env hcs t hF
  simp [IntegrationRec152.rubi722r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbbn := chc.mul_near ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by exact op.add_one_ne _ ho1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3, hbbr5, hbbs5] with x hba hbb hbc hbbr3 hbbs3 hbbr5
      hbbs5
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    have hbbs50 := K.ne_of_closed_neg_one hbbs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n / (a + b * I.fn Op1.arccosh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi722r3_holdsF_real : IntegrationRec152.rubi722r3.HoldsF .real :=
  rubi722r3_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real OrdPos.real
    OrdCalc.real

omit [CharZero 𝕜] in
/-- 7.2.2 #2: raising `m` by 1 and lowering `n` by 1. -/
private theorem rubi722r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi722r2Nondeg.conditions
      IntegrationNum1.rubi722r2Nondeg.body IntegrationNum1.rubi722r2Nondeg.result
      IntegrationNum1.rubi722r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi722r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := chc.mul_near ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3, hbbr5, hbbs5] with x hba hbb hbc hbbr3 hbbs3 hbbr5
      hbbs5
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    have hbbs50 := K.ne_of_closed_neg_one hbbs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n / (a + b * I.fn Op1.arccosh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi722r2Nondeg_holdsF_real : IntegrationNum1.rubi722r2Nondeg.HoldsF .real :=
  rubi722r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real
    OrdCalc.real

/-- 7.2.2 #6: rewriting as another integral. -/
private theorem rubi722r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (cv : CoshValues I) (fc : FunCalc I) (al : PowerAlg I P)
      (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi722r6Nondeg.conditions
      IntegrationNum1.rubi722r6Nondeg.body IntegrationNum1.rubi722r6Nondeg.result
      IntegrationNum1.rubi722r6Nondeg.integrals IntegrationNum1.rubi722r6Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi722r6Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hpc3, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := chc.mul_near ic hbb
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hpc30 := K.ne_zero _ _ hpc3
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne hbbr4.self_of_nhds (K.ne_of_closed_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_of_closed_neg_one hbbs4.self_of_nhds
  have hbbr62 := ic.root_sq _ hbbr6.self_of_nhds
  have hbbs6u0 := ic.radicand_ne hbbr6.self_of_nhds (K.ne_of_closed_neg_one hbbs6.self_of_nhds)
  have hbbs60 := K.ne_of_closed_neg_one hbbs6.self_of_nhds
  have hbi : P.powDefined (c * t) m :=
    K.defined_toInt (by grind) hi1
  have hbi0 := K.ne_zero _ _ hbi
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 c :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base c t m hmi hbi hba.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hme1 : P.powDefined c (m + 1) := K.defined_of_eq (1) hme (by push_cast; ring)
  have hti1 : I.fn Op1.cosh (-(a * b⁻¹) + (a + b * I.fn Op1.arccosh (c * t)) * b⁻¹) = c * t := by
    rw [show -(a * b⁻¹) + (a + b * I.fn Op1.arccosh (c * t)) * b⁻¹ = I.fn Op1.arccosh (c * t) by
      grind]
    exact cv.cosh_arccosh _ hbb.self_of_nhds
  have hti2 : I.fn Op1.sinh (-(a * b⁻¹) + (a + b * I.fn Op1.arccosh (c * t)) * b⁻¹) = I.root
    (-1 + c * t) 2 * I.root (1 + c * t) 2 := by
    rw [show -(a * b⁻¹) + (a + b * I.fn Op1.arccosh (c * t)) * b⁻¹ = I.fn Op1.arccosh (c * t) by
      grind]
    exact cv.sinh_arccosh _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arccosh (c * t)), P.powDefined x n :=
    K.defined_nhds _ _ hbc.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arccosh (c * t)), I.fnDefined Op1.cosh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hu3 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arccosh (c * t)), P.powDefined
    (I.fn Op1.cosh (-(a * b⁻¹) + x * b⁻¹)) m :=
    (chain (f := fun x => -(a * b⁻¹) + x * b⁻¹) (fc.cosh _)
      (((hasDerivAt_id' (a + b * I.fn Op1.arccosh (c * t))).mul_const _).const_add
      _)).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (I.fn Op1.cosh (-(a * b⁻¹) + (a + b * I.fn Op1.arccosh (c * t)) * b⁻¹)) m
      rw [hti1]
      exact hbi))
  have hu4 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arccosh (c * t)), I.fnDefined Op1.sinh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => a + b * I.fn Op1.arccosh (c * v)) h1
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs4u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).const_mul _).congr_deriv ?_
  simp only [hti1, hti2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_shift hme0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  simp only [hmp]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbbr4 hbbs4 hbbr6 hbbs6 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow c (m + 1) = W2 at *
  generalize P.pow (c * t) m = W3 at *
  generalize P.pow c m = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z1 = z3 at *
  have hbi_c : c ≠ 0 := by
    rintro rfl
    simp at hbi0
  have hbi_t : t ≠ 0 := by
    rintro rfl
    simp at hbi0
  field_simp

theorem rubi722r6Nondeg_holdsF_real : IntegrationNum1.rubi722r6Nondeg.HoldsF .real :=
  rubi722r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real
    CoshValues.real FunCalc.real PowerAlg.real OrdCalc.real

/-- 7.2.2 #5: splitting into two integrals. -/
private theorem rubi722r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi722r5Nondeg.conditions
      IntegrationNum1.rubi722r5Nondeg.body IntegrationNum1.rubi722r5Nondeg.result
      IntegrationNum1.rubi722r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi722r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hbbn := chc.mul_near ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3, hbbr5, hbbs5] with x hba hbb hbc hbbr3 hbbs3 hbbr5
      hbbs5
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    have hbbs50 := K.ne_of_closed_neg_one hbbs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => 1 + c * v) (ic.root _ hbbr5.self_of_nhds hbbs5u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => -1 + c * v) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hd2.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n * (a + b * I.fn Op1.arccosh (c * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi722r5Nondeg_holdsF_real : IntegrationNum1.rubi722r5Nondeg.HoldsF .real :=
  rubi722r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real
    OrdCalc.real real_ordb

/-- 7.3.3 #9: raising `q` by 1. -/
private theorem rubi733r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi733r9Nondeg.conditions
      IntegrationNum1.rubi733r9Nondeg.body IntegrationNum1.rubi733r9Nondeg.result
      IntegrationNum1.rubi733r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi733r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi733r9Nondeg_holdsF_real : IntegrationNum1.rubi733r9Nondeg.HoldsF .real :=
  rubi733r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi733r9Nondeg_holdsF_complex : IntegrationNum1.rubi733r9Nondeg.HoldsF .complex :=
  rubi733r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.3 #10: raising `q` by 1. -/
private theorem rubi733r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi733r10Nondeg.conditions
      IntegrationNum1.rubi733r10Nondeg.body IntegrationNum1.rubi733r10Nondeg.result
      IntegrationNum1.rubi733r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi733r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_of_closed_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi733r10Nondeg_holdsF_real : IntegrationNum1.rubi733r10Nondeg.HoldsF .real :=
  rubi733r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi733r10Nondeg_holdsF_complex : IntegrationNum1.rubi733r10Nondeg.HoldsF .complex :=
  rubi733r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #5: rewriting as another integral. -/
private theorem rubi732r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi732r5Nondeg.conditions
      IntegrationNum1.rubi732r5Nondeg.body IntegrationNum1.rubi732r5Nondeg.result
      IntegrationNum1.rubi732r5Nondeg.integrals IntegrationNum1.rubi732r5Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi732r5Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.arctanh (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (ic.arctanh_nhds _ hbb.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.arctanh (c * x)) p :=
    (((chain (f := fun x => c * x) (ic.arctanh_at _ hbb.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds ((al.ne_zero _ _ hba.self_of_nhds) : P.pow t n ≠ 0))
      fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hba hbb hbc hbd hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) p = W1 at *
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2) ^ 2) = 1 + (-(c ^ 2 * W2 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi732r5Nondeg_holdsF_real : IntegrationNum1.rubi732r5Nondeg.HoldsF .real :=
  rubi732r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem rubi732r5Nondeg_holdsF_complex : IntegrationNum1.rubi732r5Nondeg.HoldsF .complex :=
  rubi732r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.2 #6: rewriting as another integral. -/
private theorem rubi732r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi732r6Nondeg.conditions
      IntegrationNum1.rubi732r6Nondeg.body IntegrationNum1.rubi732r6Nondeg.result
      IntegrationNum1.rubi732r6Nondeg.integrals IntegrationNum1.rubi732r6Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi732r6Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.arctanh ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) p :=
    (((chain (f := fun x => (c * x)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rubi732r6Nondeg_holdsF_real : IntegrationNum1.rubi732r6Nondeg.HoldsF .real :=
  rubi732r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem rubi732r6Nondeg_holdsF_complex : IntegrationNum1.rubi732r6Nondeg.HoldsF .complex :=
  rubi732r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.2 #5: rewriting as another integral. -/
private theorem rubi732r5yNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi732r5yNondeg.conditions
      IntegrationNum1.rubi732r5yNondeg.body IntegrationNum1.rubi732r5yNondeg.result
      IntegrationNum1.rubi732r5yNondeg.integrals IntegrationNum1.rubi732r5yNondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi732r5yNondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh x) p :=
    (((chain (f := fun x => x) (ic.arctanh_at _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c + d * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rubi732r5yNondeg_holdsF_real : IntegrationNum1.rubi732r5yNondeg.HoldsF .real :=
  rubi732r5yNondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi732r5yNondeg_holdsF_complex : IntegrationNum1.rubi732r5yNondeg.HoldsF .complex :=
  rubi732r5yNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #9: rewriting as another integral. -/
private theorem rubi732r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi732r9Nondeg.conditions
      IntegrationNum1.rubi732r9Nondeg.body IntegrationNum1.rubi732r9Nondeg.result
      IntegrationNum1.rubi732r9Nondeg.integrals IntegrationNum1.rubi732r9Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi732r9Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh x) p :=
    (((chain (f := fun x => x) (ic.arctanh_at _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c + d * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rubi732r9Nondeg_holdsF_real : IntegrationNum1.rubi732r9Nondeg.HoldsF .real :=
  rubi732r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi732r9Nondeg_holdsF_complex : IntegrationNum1.rubi732r9Nondeg.HoldsF .complex :=
  rubi732r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #10: rewriting as another integral. -/
private theorem rubi732r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi732r10Nondeg.conditions
      IntegrationNum1.rubi732r10Nondeg.body IntegrationNum1.rubi732r10Nondeg.result
      IntegrationNum1.rubi732r10Nondeg.integrals IntegrationNum1.rubi732r10Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi732r10Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh (x⁻¹)) p :=
    (((chain (f := fun x => x⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi732r10Nondeg_holdsF_real : IntegrationNum1.rubi732r10Nondeg.HoldsF .real :=
  rubi732r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi732r10Nondeg_holdsF_complex : IntegrationNum1.rubi732r10Nondeg.HoldsF .complex :=
  rubi732r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.2 #13: rewriting as another integral. -/
private theorem rubi732r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi732r13Nondeg.conditions
      IntegrationNum1.rubi732r13Nondeg.body IntegrationNum1.rubi732r13Nondeg.result
      IntegrationNum1.rubi732r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi732r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : P.pow x (-n) = (P.pow x (n))⁻¹ := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = k := hcs.2.2.1.imp fun k hk => (I.toInt?_eq _ _).1 hk
    rw [hk, show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int, zpow_neg]
  simp only [hr1] at hF ⊢
  have hr2 (x : 𝕜) : ((P.pow x (n))⁻¹ * (c)⁻¹)⁻¹ = (c * P.pow x (n)) := by
    rw [mul_inv, inv_inv, inv_inv]; ring
  simp only [hr2] at hF ⊢
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (-n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (-1) (0) (0) (-n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬(P.pow x (n))⁻¹ = 0 ∧ ¬(c)⁻¹ = 0 ∨ P.powDefined ((P.pow x n)⁻¹ * c⁻¹)
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_of_closed_neg_one hbci
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rfl

theorem rubi732r13Nondeg_holdsF_real : IntegrationNum1.rubi732r13Nondeg.HoldsF .real :=
  rubi732r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem rubi732r13Nondeg_holdsF_complex : IntegrationNum1.rubi732r13Nondeg.HoldsF .complex :=
  rubi732r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

/-- 7.3.2 #6: rewriting as another integral. -/
private theorem rubi732r6yNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi732r6yNondeg.conditions
      IntegrationNum1.rubi732r6yNondeg.body IntegrationNum1.rubi732r6yNondeg.result
      IntegrationNum1.rubi732r6yNondeg.integrals IntegrationNum1.rubi732r6yNondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi732r6yNondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh (x⁻¹)) p :=
    (((chain (f := fun x => x⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi732r6yNondeg_holdsF_real : IntegrationNum1.rubi732r6yNondeg.HoldsF .real :=
  rubi732r6yNondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi732r6yNondeg_holdsF_complex : IntegrationNum1.rubi732r6yNondeg.HoldsF .complex :=
  rubi732r6yNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.2 #15: rewriting as another integral. -/
private theorem rubi732r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi732r15Nondeg.conditions
      IntegrationNum1.rubi732r15Nondeg.body IntegrationNum1.rubi732r15Nondeg.result
      IntegrationNum1.rubi732r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi732r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, hn1, hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) n :=
    hba.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + n) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 d :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base d t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hg1 : ¬P.pow (d) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci, hbi] with x hba hbb hbc hbci hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbci0 := K.ne_of_closed_neg_one hbci
    have hbi0 := K.ne_zero _ _ hbi
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((chain (f := fun v => c * P.pow v n)
    (ic.arctanh_at _ hbc.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (d * t) (m + n) = P.pow (d * t) m * P.pow (d * t) n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hba hbb hbc hbci hbi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) (m + n) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  generalize P.pow d n = W6 at *
  have hfa1 : 1 + (-(c * W5) ^ 2) = 1 + (-(c ^ 2 * W5 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W5 ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi732r15Nondeg_holdsF_real : IntegrationNum1.rubi732r15Nondeg.HoldsF .real :=
  rubi732r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem rubi732r15Nondeg_holdsF_complex : IntegrationNum1.rubi732r15Nondeg.HoldsF .complex :=
  rubi732r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

/-- 7.3.2 #16: rewriting as another integral. -/
private theorem rubi732r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi732r16Nondeg.conditions
      IntegrationNum1.rubi732r16Nondeg.body IntegrationNum1.rubi732r16Nondeg.result
      IntegrationNum1.rubi732r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi732r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hn1, hn2, hn3⟩ := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) n :=
    hba.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + n) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 d :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base d t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hg1 : ¬P.pow (d) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbdi, hbi] with x hba hbb hbc hbd hbdi hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbdi0 := K.ne_of_closed_neg_one hbdi
    have hbi0 := K.ne_zero _ _ hbi
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((chain (f := fun v => (c * P.pow v n)⁻¹)
    (ic.arctanh_at _ hbd.self_of_nhds) (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (d * t) (m + n) = P.pow (d * t) m * P.pow (d * t) n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hba hbb hbc hbd hbdi hbi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) (m + n) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  generalize P.pow d n = W6 at *
  have hfa1 : 1 + (-(c * W5)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W5 ^ 2))) * (-((c * W5) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W5 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W5 ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi732r16Nondeg_holdsF_real : IntegrationNum1.rubi732r16Nondeg.HoldsF .real :=
  rubi732r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem rubi732r16Nondeg_holdsF_complex : IntegrationNum1.rubi732r16Nondeg.HoldsF .complex :=
  rubi732r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #9: rewriting as another integral. -/
private theorem tanhFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" ConstantFactor.tanhFactor.conditions
      ConstantFactor.tanhFactor.body ConstantFactor.tanhFactor.result
      ConstantFactor.tanhFactor.integrals := by
  intro env hcs t hF
  simp [ConstantFactor.tanhFactor, ConstantFactor.outer, ConstantFactor.linear, LinearParts.affine,
    CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn Op1.arctanh c) p = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn Op1.arctanh c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem tanhFactor_holdsF_real : ConstantFactor.tanhFactor.HoldsF .real :=
  tanhFactor_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem tanhFactor_holdsF_complex : ConstantFactor.tanhFactor.HoldsF .complex :=
  tanhFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 7.3.5 #5: rewriting as another integral. -/
private theorem rubi735r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi735r5Nondeg.conditions
      IntegrationNum1.rubi735r5Nondeg.body IntegrationNum1.rubi735r5Nondeg.result
      IntegrationNum1.rubi735r5Nondeg.integrals IntegrationNum1.rubi735r5Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi735r5Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh x) p :=
    (((chain (f := fun x => x) (ic.arctanh_at _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c + d * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rubi735r5Nondeg_holdsF_real : IntegrationNum1.rubi735r5Nondeg.HoldsF .real :=
  rubi735r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi735r5Nondeg_holdsF_complex : IntegrationNum1.rubi735r5Nondeg.HoldsF .complex :=
  rubi735r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.5 #9: rewriting as another integral. -/
private theorem rubi735r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi735r9Nondeg.conditions
      IntegrationNum1.rubi735r9Nondeg.body IntegrationNum1.rubi735r9Nondeg.result
      IntegrationNum1.rubi735r9Nondeg.integrals IntegrationNum1.rubi735r9Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi735r9Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh x) p :=
    (((chain (f := fun x => x) (ic.arctanh_at _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c + d * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rubi735r9Nondeg_holdsF_real : IntegrationNum1.rubi735r9Nondeg.HoldsF .real :=
  rubi735r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi735r9Nondeg_holdsF_complex : IntegrationNum1.rubi735r9Nondeg.HoldsF .complex :=
  rubi735r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.5 #10: rewriting as another integral. -/
private theorem rubi735r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi735r10Nondeg.conditions
      IntegrationNum1.rubi735r10Nondeg.body IntegrationNum1.rubi735r10Nondeg.result
      IntegrationNum1.rubi735r10Nondeg.integrals IntegrationNum1.rubi735r10Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi735r10Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh (x⁻¹)) p :=
    (((chain (f := fun x => x⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi735r10Nondeg_holdsF_real : IntegrationNum1.rubi735r10Nondeg.HoldsF .real :=
  rubi735r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi735r10Nondeg_holdsF_complex : IntegrationNum1.rubi735r10Nondeg.HoldsF .complex :=
  rubi735r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.5 #6: rewriting as another integral. -/
private theorem rubi735r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi735r6Nondeg.conditions
      IntegrationNum1.rubi735r6Nondeg.body IntegrationNum1.rubi735r6Nondeg.result
      IntegrationNum1.rubi735r6Nondeg.integrals IntegrationNum1.rubi735r6Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi735r6Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh (x⁻¹)) p :=
    (((chain (f := fun x => x⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi735r6Nondeg_holdsF_real : IntegrationNum1.rubi735r6Nondeg.HoldsF .real :=
  rubi735r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi735r6Nondeg_holdsF_complex : IntegrationNum1.rubi735r6Nondeg.HoldsF .complex :=
  rubi735r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.5 #9: rewriting as another integral. -/
private theorem tanhMiscFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" ConstantFactor.tanhMiscFactor.conditions
      ConstantFactor.tanhMiscFactor.body ConstantFactor.tanhMiscFactor.result
      ConstantFactor.tanhMiscFactor.integrals := by
  intro env hcs t hF
  simp [ConstantFactor.tanhMiscFactor, ConstantFactor.outer, ConstantFactor.linear,
    LinearParts.affine, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn Op1.arctanh c) p = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn Op1.arctanh c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem tanhMiscFactor_holdsF_real : ConstantFactor.tanhMiscFactor.HoldsF .real :=
  tanhMiscFactor_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem tanhMiscFactor_holdsF_complex : ConstantFactor.tanhMiscFactor.HoldsF .complex :=
  tanhMiscFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.6 #1: rewriting as another integral. -/
private theorem rubi716r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi716r1Nondeg.conditions
      IntegrationNum1.rubi716r1Nondeg.body IntegrationNum1.rubi716r1Nondeg.result
      IntegrationNum1.rubi716r1Nondeg.integrals IntegrationNum1.rubi716r1Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi716r1Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hban := ic.arcsinh_near (r := fun x => 1 + (c + d * x) ^ 2) hba (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c + d * x) ^ 2) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c + d * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c + d * x) ^ 2) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arcsinh x :=
    ic.arcsinh_nhds _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arcsinh x) n :=
    (((chain (f := fun x => x) (ic.arcsinh_at (r := 1 + (c + d * t) ^ 2) hba.self_of_nhds
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbar2 hbas2 h1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c + d * t)) n = W1 at *
  generalize I.root (1 + (c + d * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c + d * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp

theorem rubi716r1Nondeg_holdsF_real : IntegrationNum1.rubi716r1Nondeg.HoldsF .real :=
  rubi716r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi716r1Nondeg_holdsF_complex : IntegrationNum1.rubi716r1Nondeg.HoldsF .complex :=
  rubi716r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.6 #2: rewriting as another integral. -/
private theorem rubi716r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi716r2Nondeg.conditions
      IntegrationNum1.rubi716r2Nondeg.body IntegrationNum1.rubi716r2Nondeg.result
      IntegrationNum1.rubi716r2Nondeg.integrals IntegrationNum1.rubi716r2Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi716r2Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbbn := ic.arcsinh_near (r := fun x => 1 + (c + d * x) ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c + d * x) ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c + d * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c + d * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arcsinh x :=
    ic.arcsinh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arcsinh x) n :=
    (((chain (f := fun x => x) (ic.arcsinh_at (r := 1 + (c + d * t) ^ 2) hbb.self_of_nhds
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c + d * t)) n = W1 at *
  generalize I.root (1 + (c + d * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c + d * t) = z2 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  field_simp

theorem rubi716r2Nondeg_holdsF_real : IntegrationNum1.rubi716r2Nondeg.HoldsF .real :=
  rubi716r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi716r2Nondeg_holdsF_complex : IntegrationNum1.rubi716r2Nondeg.HoldsF .complex :=
  rubi716r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.6 #2: rewriting as another integral. -/
private theorem sinhFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" ConstantFactor.sinhFactor.conditions
      ConstantFactor.sinhFactor.body ConstantFactor.sinhFactor.result
      ConstantFactor.sinhFactor.integrals := by
  intro env hcs t hF
  simp [ConstantFactor.sinhFactor, ConstantFactor.outer, ConstantFactor.linear, LinearParts.affine,
    CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn Op1.arcsinh c) n = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn Op1.arcsinh c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem sinhFactor_holdsF_real : ConstantFactor.sinhFactor.HoldsF .real :=
  sinhFactor_holdsF Interp.real PowerExt.real PowerCalc.real

theorem sinhFactor_holdsF_complex : ConstantFactor.sinhFactor.HoldsF .complex :=
  sinhFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 7.1.3 #2: closed form. -/
private theorem rubi713r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi713r2Nondeg.conditions
      IntegrationNum1.rubi713r2Nondeg.body IntegrationNum1.rubi713r2Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi713r2Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hban := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hba (fun x => by ring)
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hban.1
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbdu0 := ic.radicand_ne hbc.self_of_nhds (K.ne_of_closed_neg_one hbd.self_of_nhds)
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbar4.self_of_nhds hbas4u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbc.self_of_nhds hbdu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbd0)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hba.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n * (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbar4 hbas4 hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize hz2 : a + b * z3 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi713r2Nondeg_holdsF_real : IntegrationNum1.rubi713r2Nondeg.HoldsF .real :=
  rubi713r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi713r2Nondeg_holdsF_complex : IntegrationNum1.rubi713r2Nondeg.HoldsF .complex :=
  rubi713r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.1.4 #23: raising `p` by 1. -/
private theorem rubi714r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi714r23Nondeg.conditions
      IntegrationNum1.rubi714r23Nondeg.body IntegrationNum1.rubi714r23Nondeg.result
      IntegrationNum1.rubi714r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi714r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hbbn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbr22 := ic.root_sq _ hbbr2.self_of_nhds
  have hbbs2u0 := ic.radicand_ne hbbr2.self_of_nhds (K.ne_of_closed_neg_one hbbs2.self_of_nhds)
  have hbbs20 := K.ne_of_closed_neg_one hbbs2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr2, hbbs2] with x hba hbb hbbr2 hbbs2
    have hba0 := K.ne_zero _ _ hba
    have hbbs20 := K.ne_of_closed_neg_one hbbs2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (p + 1) = P.pow (d + e * t ^ 2) p * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbr2 hbbs2 hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (p + 1) = W1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi714r23Nondeg_holdsF_real : IntegrationNum1.rubi714r23Nondeg.HoldsF .real :=
  rubi714r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi714r23Nondeg_holdsF_complex : IntegrationNum1.rubi714r23Nondeg.HoldsF .complex :=
  rubi714r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.1.4 #17: splitting into two integrals. -/
private theorem rubi714r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi714r17Nondeg.conditions
      IntegrationNum1.rubi714r17Nondeg.body IntegrationNum1.rubi714r17Nondeg.result
      IntegrationNum1.rubi714r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi714r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hi1, hl1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hg1 : ¬(c ^ 2 * d) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hg3 : ¬c ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (((((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr5.self_of_nhds hbbs5u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbe0)).const_mul _).fun_mul
    h1).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n / (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbr5 hbbs5 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize P.pow (f * t) m = W5 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * z2 := ⟨z1 * z2⁻¹, by field_simp⟩
  obtain rfl : d = kk ^ 2 :=
    mul_right_cancel₀ hbbs5u0 (by linear_combination -hbd2 + kk ^ 2 * hbbr52)
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  field_simp
  obtain ⟨hff, htt⟩ := mul_ne_zero_iff.1 hba0
  simp only [hbbr52]
  field_simp
  grind

theorem rubi714r17Nondeg_holdsF_real : IntegrationNum1.rubi714r17Nondeg.HoldsF .real :=
  rubi714r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    real_ord

theorem rubi714r17Nondeg_holdsF_complex : IntegrationNum1.rubi714r17Nondeg.HoldsF .complex :=
  rubi714r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

/-- 7.1.4 #15: lowering `m` by 1 and raising `n` by 1. -/
private theorem c714r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (rp : RootPow I P) (rm : RootMul I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationCorrected.c714r15.conditions
      IntegrationCorrected.c714r15.body IntegrationCorrected.c714r15.result
      IntegrationCorrected.c714r15.integrals := by
  intro env hcs t hF
  simp [IntegrationCorrected.c714r15, Next2Hyper.Corrected.rubi714r15Nondeg,
    IntegrationNum1.rubi714r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, he2, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hbcn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hbw6 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c ^ 2 * x ^ 2) p :=
    (hbcr4.and hbcs4).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne h1 (K.ne_of_closed_neg_one h2))
  have hbw60 := K.ne_zero _ _ hbw6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c ^ 2 * x ^ 2) (p + (-1)) :=
    hbw6.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hrm : P.powDefined d p ∧
      P.pow (d + c ^ 2 * d * t ^ 2) p =
        P.pow d p * P.pow (1 + c ^ 2 * t ^ 2) p := by
    have h := hbb.self_of_nhds
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)) h
  have hme := hrm.1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => 1 + c ^ 2 * v ^ 2)
    (ic.root _ hbcr4.self_of_nhds hbcs4u0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => d + c ^ 2 * d * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hd3.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hbc.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n * (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (1 + c ^ 2 * t ^ 2) (p + (-1)) = P.pow (1 + c ^ 2 * t ^ 2) p /
    (1 + c ^ 2 * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbw60 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbw60)).symm
  have hp3 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hrm.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbw6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize P.pow (1 + c ^ 2 * t ^ 2) (p + (-1)) = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) p = W4 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize P.pow (1 + c ^ 2 * t ^ 2) p = W5 at *
  generalize P.pow (f * t) (m + (-1)) = W6 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (f * t) m = W7 at *
  generalize P.pow d p = W8 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + c ^ 2 * d * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  generalize hz7 : 1 + c ^ 2 * t ^ 2 = z7 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4 hz7
  grind

theorem c714r15_holdsF_real : IntegrationCorrected.c714r15.HoldsF .real :=
  c714r15_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real RootPow.real RootMul.real
    real_ord

omit [CharZero 𝕜] in
/-- 7.1.5 #2: raising `m` by 1 and lowering `n` by 1. -/
private theorem rubi715r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi715r2Nondeg.conditions
      IntegrationNum1.rubi715r2Nondeg.body IntegrationNum1.rubi715r2Nondeg.result
      IntegrationNum1.rubi715r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi715r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n / (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi715r2Nondeg_holdsF_real : IntegrationNum1.rubi715r2Nondeg.HoldsF .real :=
  rubi715r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi715r2Nondeg_holdsF_complex : IntegrationNum1.rubi715r2Nondeg.HoldsF .complex :=
  rubi715r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.5 #11: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi715r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (rm : RootMul I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi715r11Nondeg.conditions
      IntegrationNum1.rubi715r11Nondeg.body IntegrationNum1.rubi715r11Nondeg.result
      IntegrationNum1.rubi715r11Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi715r11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, ho2, hl1, -, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hrd := rm.root_pos d (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => f + g * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hd2.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + (c * t) ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hal1 : I.root (d + c ^ 2 * d * t ^ 2) 2 = I.root d 2 * I.root (1 + (c * t) ^ 2) 2 := by
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring]
    exact rm.root _ _ (by tauto) hbbr5.self_of_nhds
  simp only [hal1]
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n * (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (m + (-1)) = P.pow (f + g * t) m / (f + g * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize P.pow (f + g * t) (m + (-1)) = W3 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z2 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W4 at *
  generalize I.root d 2 = z4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi715r11Nondeg_holdsF_real : IntegrationNum1.rubi715r11Nondeg.HoldsF .real :=
  rubi715r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real RootMul.real
    OrdCalc.real real_ord

omit [CharZero 𝕜] in
/-- 7.2.5 #2: raising `m` by 1 and lowering `n` by 1. -/
private theorem rubi725r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi725r2Nondeg.conditions
      IntegrationNum1.rubi725r2Nondeg.body IntegrationNum1.rubi725r2Nondeg.result
      IntegrationNum1.rubi725r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi725r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := chc.mul_near ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∧ ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (-1 + c * x) 2 * I.root (1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3, hbbr5, hbbs5] with x hba hbb hbc hbbr3 hbbs3 hbbr5
      hbbs5
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    have hbbs50 := K.ne_of_closed_neg_one hbbs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n / (a + b * I.fn Op1.arccosh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi725r2Nondeg_holdsF_real : IntegrationNum1.rubi725r2Nondeg.HoldsF .real :=
  rubi725r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real
    OrdCalc.real

omit [CharZero 𝕜] in
/-- 7.2.6 #1: rewriting as another integral. -/
private theorem rubi726r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi726r1Nondeg.conditions
      IntegrationNum1.rubi726r1Nondeg.body IntegrationNum1.rubi726r1Nondeg.result
      IntegrationNum1.rubi726r1Nondeg.integrals IntegrationNum1.rubi726r1Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi726r1Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hban := chc.near ic hba (Or.inr (by tauto))
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + (c + d * x)) 2 := hban.1.mono fun _ h => h.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (-1 + (c + d * x)) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c + d * x)) 2 := hban.1.mono fun _ h => h.2
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c + d * x)) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arccosh x :=
    chc.nhds _ hba.self_of_nhds hbas2u0
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arccosh x) n :=
    (((chain (f := fun x => x) (chc.arccosh _ hba.self_of_nhds hbas2u0)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbar2 hbas2 hbar4 hbas4 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c + d * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c + d * t) = z1 at *
  generalize I.root (-1 + (c + d * t)) 2 = z2 at *
  generalize I.root (1 + (c + d * t)) 2 = z3 at *
  generalize hz2 : a + b * z1 = z2 at *
  field_simp

theorem rubi726r1Nondeg_holdsF_real : IntegrationNum1.rubi726r1Nondeg.HoldsF .real :=
  rubi726r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

omit [CharZero 𝕜] in
/-- 7.2.6 #2: rewriting as another integral. -/
private theorem rubi726r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi726r2Nondeg.conditions
      IntegrationNum1.rubi726r2Nondeg.body IntegrationNum1.rubi726r2Nondeg.result
      IntegrationNum1.rubi726r2Nondeg.integrals IntegrationNum1.rubi726r2Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi726r2Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbbn := chc.near ic hbb (Or.inr (by tauto))
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + (c + d * x)) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (-1 + (c + d * x)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c + d * x)) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c + d * x)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arccosh x :=
    chc.nhds _ hbb.self_of_nhds hbbs3u0
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arccosh x) n :=
    (((chain (f := fun x => x) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c + d * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c + d * t) = z1 at *
  generalize I.root (-1 + (c + d * t)) 2 = z2 at *
  generalize I.root (1 + (c + d * t)) 2 = z3 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi726r2Nondeg_holdsF_real : IntegrationNum1.rubi726r2Nondeg.HoldsF .real :=
  rubi726r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

omit [CharZero 𝕜] in
/-- 7.2.6 #2: rewriting as another integral. -/
private theorem coshFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" ConstantFactor.coshFactor.conditions
      ConstantFactor.coshFactor.body ConstantFactor.coshFactor.result
      ConstantFactor.coshFactor.integrals := by
  intro env hcs t hF
  simp [ConstantFactor.coshFactor, ConstantFactor.outer, ConstantFactor.linear, LinearParts.affine,
    CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn Op1.arccosh c) n = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn Op1.arccosh c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem coshFactor_holdsF_real : ConstantFactor.coshFactor.HoldsF .real :=
  coshFactor_holdsF Interp.real PowerExt.real PowerCalc.real

theorem coshFactor_holdsF_complex : ConstantFactor.coshFactor.HoldsF .complex :=
  coshFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 7.1.3 #5: splitting into two integrals. -/
private theorem asinhRootParts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Lp51HyperRules.asinhRootParts.conditions
      Lp51HyperRules.asinhRootParts.body Lp51HyperRules.asinhRootParts.result
      Lp51HyperRules.asinhRootParts.integrals := by
  intro env hcs t hF
  simp [Lp51HyperRules.asinhRootParts, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hba2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v))
    hbc.self_of_nhds (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2)
    hbb.self_of_nhds (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbbs30)).const_mul
    _).fun_mul h1).fun_neg)).fun_add ((((chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbbs30)).const_mul
    _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n / (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbr3 hbbs3 hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem asinhRootParts_holdsF_real : Lp51HyperRules.asinhRootParts.HoldsF .real :=
  asinhRootParts_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem asinhRootParts_holdsF_complex : Lp51HyperRules.asinhRootParts.HoldsF .complex :=
  asinhRootParts_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.1.4 #9: splitting into two integrals. -/
private theorem asinhWeightedRoot_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp52HyperRules.asinhWeightedRoot.conditions
      Lp52HyperRules.asinhWeightedRoot.body Lp52HyperRules.asinhWeightedRoot.result
      Lp52HyperRules.asinhWeightedRoot.integrals := by
  intro env hcs t hF
  simp [Lp52HyperRules.asinhWeightedRoot, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hl1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbcn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbcr4, hbcs4] with x hba hbb hbc hbd hbcr4 hbcs4
    have hba0 := K.ne_zero _ _ hba
    have hbd0 := K.ne_zero _ _ hbd
    have hbcs40 := K.ne_of_closed_neg_one hbcs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hbb2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v))
    hbd.self_of_nhds (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2)
    hbc.self_of_nhds (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbcs40)).const_mul
    _).fun_mul h1).fun_neg)).fun_add (((((chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbcs40)).const_mul
    _).fun_mul h2).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n / (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_shift hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbcr4 hbcs4 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * z2 := ⟨z1 * z2⁻¹, by field_simp⟩
  obtain rfl : d = kk ^ 2 :=
    mul_right_cancel₀ hbcs4u0 (by linear_combination -hbb2 + kk ^ 2 * hbcr42)
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  obtain ⟨hff, htt⟩ := mul_ne_zero_iff.1 hba0
  simp only [hbcr42]
  field_simp
  grind

theorem asinhWeightedRoot_holdsF_real : Lp52HyperRules.asinhWeightedRoot.HoldsF .real :=
  asinhWeightedRoot_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    real_ord

theorem asinhWeightedRoot_holdsF_complex : Lp52HyperRules.asinhWeightedRoot.HoldsF .complex :=
  asinhWeightedRoot_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 7.1.5 #18: rewriting as another integral. -/
private theorem asinhRootSubstNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (rm : RootMul I P) (iv : InvValues I) (fc : FunCalc I) (al : PowerAlg I P)
      (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" Lp46HyperRules.asinhRootSubstNondeg.conditions
      Lp46HyperRules.asinhRootSubstNondeg.body Lp46HyperRules.asinhRootSubstNondeg.result
      Lp46HyperRules.asinhRootSubstNondeg.integrals Lp46HyperRules.asinhRootSubstNondeg.substs := by
  intro env hcs t hF
  simp [Lp46HyperRules.asinhRootSubstNondeg, Lp46HyperRules.asinhRootSubst, CondF, DefinedF, evalF,
    substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, -, -, hn1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hfx : P.powDefined (c * f + g * (c * t)) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring]
    exact K.defined_toInt (mul_ne_zero (by tauto) hba0) hi1
  have hfx0 := K.ne_zero _ _ hfx
  have hfxw := al.ne_zero _ _ hfx
  have hfc : P.powDefined (c) m := K.defined_toInt (by tauto) hi1
  have hfc0 := K.ne_zero _ _ hfc
  have hfcw := al.ne_zero _ _ hfc
  have hd1 : P.powDefined c (m + 1) := by
    have h := hfc
    exact K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬P.pow (c) (m + 1) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hg2 : ¬I.root (d) 2 = 0 := by exact (rm.root_pos d (by tauto)).2
  have hrd := rm.root_pos d (by tauto)
  have hti1 : I.fn Op1.sinh (I.fn Op1.arcsinh (c * t)) = c * t := by
    exact iv.sinh_arcsinh _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn Op1.arcsinh (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn Op1.arcsinh (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.fn Op1.arcsinh (c * t)), I.fnDefined Op1.sinh x :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hu3 : ∀ᶠ x in 𝓝 (I.fn Op1.arcsinh (c * t)), P.powDefined (c * f + g * I.fn Op1.sinh x) m :=
    (((chain (f := fun x => x) (fc.sinh _) (hasDerivAt_id' (I.fn Op1.arcsinh (c * t)))).const_mul
      _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (c * f + g * I.fn Op1.sinh (I.fn Op1.arcsinh (c * t))) m
      rw [hti1]
      exact hfx))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => I.fn Op1.arcsinh (c * v)) h1
    (chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + (c * t) ^ 2) hbb.self_of_nhds (by ring))
    ((hasDerivAt_id' t).const_mul _))).const_mul _).congr_deriv ?_
  simp only [hti1]
  have hal1 : P.pow (c * f + g * (c * t)) m = P.pow c m * P.pow (f + g * t) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring] at hfx ⊢
    exact (al.mul_base _ _ _ (Or.inl (hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk)) hfx
      hba.self_of_nhds).2
  simp only [hal1]
  have hal2 : I.root (d + c ^ 2 * d * t ^ 2) 2 = I.root d 2 * I.root (1 + (c * t) ^ 2) 2 := by
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring]
    exact rm.root _ _ (by tauto) hbbr5.self_of_nhds
  simp only [hal2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_shift hfc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hu1 hu2 hu3 hba hbb hbc hbd hbe hbbr5 hbbs5 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z2 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W2 at *
  generalize P.pow c (m + 1) = W3 at *
  generalize I.root d 2 = z4 at *
  generalize P.pow c m = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hz8 : c * f + g * (c * t) = z8 at *
  field_simp

theorem asinhRootSubstNondeg_holdsF_real : Lp46HyperRules.asinhRootSubstNondeg.HoldsF .real :=
  asinhRootSubstNondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real RootMul.real
    InvValues.real FunCalc.real PowerAlg.real OrdCalc.real

/-- 7.2.4 #13: splitting into two integrals. -/
private theorem acoshWeightedRoot_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp52HyperRules.acoshWeightedRoot.conditions
      Lp52HyperRules.acoshWeightedRoot.body Lp52HyperRules.acoshWeightedRoot.result
      Lp52HyperRules.acoshWeightedRoot.integrals := by
  intro env hcs t hF
  simp [Lp52HyperRules.acoshWeightedRoot, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hl1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbcn := chc.mul_near ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne hbcr6.self_of_nhds (K.ne_of_closed_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_of_closed_neg_one hbcs6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbcr4, hbcs4, hbcr6, hbcs6] with x hba hbb hbc hbd hbcr4
      hbcs4 hbcr6 hbcs6
    have hba0 := K.ne_zero _ _ hba
    have hbd0 := K.ne_zero _ _ hbd
    have hbcs40 := K.ne_of_closed_neg_one hbcs4
    have hbcs60 := K.ne_of_closed_neg_one hbcs6
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hbb2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v))
    hbd.self_of_nhds (((chain (f := fun v => c * v) (chc.arccosh _ hbc.self_of_nhds hbcs4u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (((((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbb.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => 1 + c * v) (ic.root _ hbcr6.self_of_nhds hbcs6u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => -1 + c * v) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_inv (by grind))).const_mul _).fun_mul
    h1).fun_neg)).fun_add (((((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (((chain (f := fun v => 1 + c * v) (ic.root _ hbcr6.self_of_nhds hbcs6u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => -1 + c * v) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_inv (by grind))).const_mul _).fun_mul
    h2).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n / (a + b * I.fn Op1.arccosh (c * t)) ^ 1 := by
    rw [K.pow_shift hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arccosh (c * t) = z2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize I.root (-1 + c * t) 2 = z3 at *
  generalize I.root (1 + c * t) 2 = z4 at *
  generalize P.pow (f * t) m = W5 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * (z3 * z4) := ⟨z1 * (z3 * z4)⁻¹, by field_simp⟩
  obtain rfl : d = -kk ^ 2 :=
    mul_right_cancel₀ (mul_ne_zero hbcs4u0 hbcs6u0)
      (by linear_combination hbb2 - kk ^ 2 * (hbcr42 * z4 ^ 2 + (-1 + c * t) * hbcr62))
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  obtain ⟨hff, htt⟩ := mul_ne_zero_iff.1 hba0
  simp only [hbcr42, hbcr62]
  field_simp
  grind

theorem acoshWeightedRoot_holdsF_real : Lp52HyperRules.acoshWeightedRoot.HoldsF .real :=
  acoshWeightedRoot_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real
    OrdCalc.real real_ord

/-- 7.3.1 #1: lowering `p` by 1. -/
private theorem atanhPowerParts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Lp44HyperRules.atanhPowerParts.conditions
      Lp44HyperRules.atanhPowerParts.body Lp44HyperRules.atanhPowerParts.result
      Lp44HyperRules.atanhPowerParts.integrals := by
  intro env hcs t hF
  simp [Lp44HyperRules.atanhPowerParts, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * P.pow x n)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbi] with x hba hbb hbc hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh (c * P.pow v n)) hbc.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (ic.arctanh_at _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * P.pow t n)) p / (a + b * I.fn Op1.arctanh (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp2 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2]
  clear hba hbb hbc hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) p = W2 at *
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hfa1 : 1 + (-(c * W4) ^ 2) = 1 + (-(c ^ 2 * W4 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W4 ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp
  subst hz3
  grind

theorem atanhPowerParts_holdsF_real : Lp44HyperRules.atanhPowerParts.HoldsF .real :=
  atanhPowerParts_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem atanhPowerParts_holdsF_complex : Lp44HyperRules.atanhPowerParts.HoldsF .complex :=
  atanhPowerParts_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.1 #2: lowering `p` by 1. -/
private theorem cothPowerParts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Lp44HyperRules.cothPowerParts.conditions
      Lp44HyperRules.cothPowerParts.body Lp44HyperRules.cothPowerParts.result
      Lp44HyperRules.cothPowerParts.integrals := by
  intro env hcs t hF
  simp [Lp44HyperRules.cothPowerParts, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * P.pow x n)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_of_closed_neg_one hbci
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh ((c * P.pow v n)⁻¹)) hbd.self_of_nhds
    (((chain (f := fun v => (c * P.pow v n)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_inv (by grind))).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p / (a + b * I.fn Op1.arctanh
    ((c * P.pow t n)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp2 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p = W2 at *
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hfa1 : 1 + (-(c * W4)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W4 ^ 2))) * (-((c * W4) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W4 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W4 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp
  subst hz6
  grind

theorem cothPowerParts_holdsF_real : Lp44HyperRules.cothPowerParts.HoldsF .real :=
  cothPowerParts_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem cothPowerParts_holdsF_complex : Lp44HyperRules.cothPowerParts.HoldsF .complex :=
  cothPowerParts_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.2 #7: lowering `p` by 1. -/
private theorem atanhWeightedParts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Lp45HyperRules.atanhWeightedParts.conditions
      Lp45HyperRules.atanhWeightedParts.body Lp45HyperRules.atanhWeightedParts.result
      Lp45HyperRules.atanhWeightedParts.integrals := by
  intro env hcs t hF
  simp [Lp45HyperRules.atanhWeightedParts, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * P.pow x n)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_of_closed_neg_one hbci
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * P.pow v n)) hbd.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (ic.arctanh_at _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * P.pow t n)) p / (a + b * I.fn Op1.arctanh (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp4 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) p = W2 at *
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + n) = W4 at *
  generalize P.pow t (2 * n) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  have hfa1 : 1 + (-(c * W7) ^ 2) = 1 + (-(c ^ 2 * W7 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W7 ^ 2)) = zW at *
  generalize hz4 : a + b * z1 = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem atanhWeightedParts_holdsF_real : Lp45HyperRules.atanhWeightedParts.HoldsF .real :=
  atanhWeightedParts_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem atanhWeightedParts_holdsF_complex : Lp45HyperRules.atanhWeightedParts.HoldsF .complex :=
  atanhWeightedParts_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.2 #8: lowering `p` by 1. -/
private theorem cothWeightedParts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Lp45HyperRules.cothWeightedParts.conditions
      Lp45HyperRules.cothWeightedParts.body Lp45HyperRules.cothWeightedParts.result
      Lp45HyperRules.cothWeightedParts.integrals := by
  intro env hcs t hF
  simp [Lp45HyperRules.cothWeightedParts, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * P.pow x n)⁻¹)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbdi] with x hba hbb hbc hbd hbe hbdi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbe0 := K.ne_zero _ _ hbe
    have hbdi0 := K.ne_of_closed_neg_one hbdi
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * P.pow v n)⁻¹))
    hbe.self_of_nhds (((chain (f := fun v => (c * P.pow v n)⁻¹) (ic.arctanh_at _ hbd.self_of_nhds)
    (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_inv (by grind))).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p / (a + b * I.fn Op1.arctanh
    ((c * P.pow t n)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp4 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p = W2 at *
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + n) = W4 at *
  generalize P.pow t (2 * n) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  have hfa1 : 1 + (-(c * W7)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W7 ^ 2))) * (-((c * W7) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W7 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W7 ^ 2)) = zW at *
  generalize hz7 : a + b * z1 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz7
  grind

theorem cothWeightedParts_holdsF_real : Lp45HyperRules.cothWeightedParts.HoldsF .real :=
  cothWeightedParts_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem cothWeightedParts_holdsF_complex : Lp45HyperRules.cothWeightedParts.HoldsF .complex :=
  cothWeightedParts_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.2 #16: rewriting as another integral. -/
private theorem weightedCothPower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp40HyperRules.weightedCothPower.conditions
      Lp40HyperRules.weightedCothPower.body Lp40HyperRules.weightedCothPower.result
      Lp40HyperRules.weightedCothPower.integrals := by
  intro env hcs t hF
  simp [Lp40HyperRules.weightedCothPower, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : P.pow x (-n) = (P.pow x (n))⁻¹ := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = k := hcs.2.2.1.imp fun k hk => (I.toInt?_eq _ _).1 hk
    rw [hk, show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int, zpow_neg]
  simp only [hr1] at hF ⊢
  have hr2 (x : 𝕜) : (c * P.pow x (n))⁻¹ = ((P.pow x (n))⁻¹ * (c)⁻¹) := by
    rw [mul_inv]; ring
  simp only [hr2] at hF ⊢
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-((P.pow x n)⁻¹ * c⁻¹) ^ 2) = 0 ∨ P.powDefined
    (1 + (-((P.pow x n)⁻¹ * c⁻¹) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (-n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (-1) (0) (0) (-n) h h (by push_cast; ring)).1
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  ring

theorem weightedCothPower_holdsF_real : Lp40HyperRules.weightedCothPower.HoldsF .real :=
  weightedCothPower_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem weightedCothPower_holdsF_complex : Lp40HyperRules.weightedCothPower.HoldsF .complex :=
  weightedCothPower_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

/-- 7.3.6 #2: rewriting as another integral. -/
private theorem weightedOddExpArtanh_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ae : ArtanhExp I P) (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Lp39HyperRules.weightedOddExpArtanh.conditions
      Lp39HyperRules.weightedOddExpArtanh.body Lp39HyperRules.weightedOddExpArtanh.result
      Lp39HyperRules.weightedOddExpArtanh.integrals := by
  intro env hcs t hF
  simp [Lp39HyperRules.weightedOddExpArtanh, Lp39HyperRules.inv, Lp39HyperRules.oddExpArtanh,
    Lp39HyperRules.mone, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hae := fun x (ha : I.fnDefined Op1.arctanh (a * x)) => ae.odd (a * x) ((n + -1) * 2⁻¹) ha
  simp only [show (n + -1) * 2⁻¹ + 1 = (n + 1) * 2⁻¹ by ring, mul_pow,
    show 2 * ((n + -1) * 2⁻¹) + 1 = n by ring] at hae
  have hm := hbb.mono fun x h => (hae x h).1
  have hq := hbb.mono fun x h => (hae x h).2.1
  have hs := hbb.mono fun x h => (hae x h).2.2.1
  have hw : ∀ᶠ x in 𝓝 t, ¬P.pow (1 + (-(a * x))) ((n + -1) * 2⁻¹) = 0 ∧
      ¬I.root (1 + (-(a ^ 2 * x ^ 2))) 2 = 0 ∨
      P.powDefined (P.pow (1 + (-(a * x))) ((n + -1) * 2⁻¹) * I.root (1 + (-(a ^ 2 * x ^ 2))) 2)
        (-1) :=
    hbb.mono fun x h => Or.inl ⟨al.ne_zero _ _ (hae x h).2.1, (hae x h).2.2.2.1⟩
  have hr := (hae t hbb.self_of_nhds).2.2.2.2
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rw [hr]
  ring

theorem weightedOddExpArtanh_holdsF_real : Lp39HyperRules.weightedOddExpArtanh.HoldsF .real :=
  weightedOddExpArtanh_holdsF Interp.real PowerExt.real PowerCalc.real ArtanhExp.real InvCalc.real
    PowerAlg.real

/-- 7.3.6 #18: rewriting as another integral. -/
private theorem atanhExpSplitNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ae : ArtanhExp I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Lp50HyperRules.atanhExpSplitNondeg.conditions
      Lp50HyperRules.atanhExpSplitNondeg.body Lp50HyperRules.atanhExpSplitNondeg.result
      Lp50HyperRules.atanhExpSplitNondeg.integrals := by
  intro env hcs t hF
  simp [Lp50HyperRules.atanhExpSplitNondeg, Lp50HyperRules.atanhExpSplit, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hio1, hi1⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hae := fun x (hp : P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) p)
    (ha : I.fnDefined Op1.arctanh (a * x)) =>
    ae.split (c) (a * x) p (n * 2⁻¹) ha (by rwa [show (c) * (1 + -((a * x) ^ 2)) = c +
      (-(a ^ 2 * c)) * x ^ 2 by ring])
  have hm : ∀ᶠ x in 𝓝 t, P.powDefined (1 + -(a * x)) (p + -(n * 2⁻¹)) := (hba.and hbb).mono fun x h
    => by
    have h := (hae x h.1 h.2).1
    rwa [show 1 + -(a * x) = 1 + -(a * x) by ring] at h
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (1 + a * x) (p + n * 2⁻¹) := (hba.and hbb).mono fun x h => by
    have h := (hae x h.1 h.2).2.1
    rwa [show 1 + (a * x) = 1 + a * x by ring] at h
  have hc := (hae t hba.self_of_nhds hbb.self_of_nhds).2.2.1
  have hr := (hae t hba.self_of_nhds hbb.self_of_nhds).2.2.2
  rw [show 2 * (n * 2⁻¹) = n by ring, show (c) * (1 + -((a * t) ^ 2)) = c + (-(a ^ 2 * c)) * t ^ 2
    by ring,
    show 1 + -(a * t) = 1 + -(a * t) by ring, show 1 + (a * t) = 1 + a * t by ring] at hr
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  linear_combination -hr

theorem atanhExpSplitNondeg_holdsF_real : Lp50HyperRules.atanhExpSplitNondeg.HoldsF .real :=
  atanhExpSplitNondeg_holdsF Interp.real PowerExt.real PowerCalc.real ArtanhExp.real InvCalc.real

/-- 7.3.6 #29: rewriting as another integral. -/
private theorem atanhWeightedExpSplitNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I)
  (K : PowerCalc I P)
    (ae : ArtanhExp I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Lp50HyperRules.atanhWeightedExpSplitNondeg.conditions
      Lp50HyperRules.atanhWeightedExpSplitNondeg.body
        Lp50HyperRules.atanhWeightedExpSplitNondeg.result
      Lp50HyperRules.atanhWeightedExpSplitNondeg.integrals := by
  intro env hcs t hF
  simp [Lp50HyperRules.atanhWeightedExpSplitNondeg, Lp50HyperRules.atanhWeightedExpSplit, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hio1, hi1⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hae := fun x (hp : P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) p)
    (ha : I.fnDefined Op1.arctanh (a * x)) =>
    ae.split (c) (a * x) p (n * 2⁻¹) ha (by rwa [show (c) * (1 + -((a * x) ^ 2)) = c +
      (-(a ^ 2 * c)) * x ^ 2 by ring])
  have hm : ∀ᶠ x in 𝓝 t, P.powDefined (1 + -(a * x)) (p + -(n * 2⁻¹)) := (hbb.and hbc).mono fun x h
    => by
    have h := (hae x h.1 h.2).1
    rwa [show 1 + -(a * x) = 1 + -(a * x) by ring] at h
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (1 + a * x) (p + n * 2⁻¹) := (hbb.and hbc).mono fun x h => by
    have h := (hae x h.1 h.2).2.1
    rwa [show 1 + (a * x) = 1 + a * x by ring] at h
  have hc := (hae t hbb.self_of_nhds hbc.self_of_nhds).2.2.1
  have hr := (hae t hbb.self_of_nhds hbc.self_of_nhds).2.2.2
  rw [show 2 * (n * 2⁻¹) = n by ring, show (c) * (1 + -((a * t) ^ 2)) = c + (-(a ^ 2 * c)) * t ^ 2
    by ring,
    show 1 + -(a * t) = 1 + -(a * t) by ring, show 1 + (a * t) = 1 + a * t by ring] at hr
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  linear_combination -P.pow t m * hr

theorem atanhWeightedExpSplitNondeg_holdsF_real : Lp50HyperRules.atanhWeightedExpSplitNondeg.HoldsF
  .real :=
  atanhWeightedExpSplitNondeg_holdsF Interp.real PowerExt.real PowerCalc.real ArtanhExp.real
    InvCalc.real

/-- 7.3.6 #33: rewriting as another integral. -/
private theorem quadraticAtanhGuarded_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ae : ArtanhExp I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Lp56.quadraticAtanhGuarded.conditions
      Lp56.quadraticAtanhGuarded.body Lp56.quadraticAtanhGuarded.result
      Lp56.quadraticAtanhGuarded.integrals := by
  intro env hcs t hF
  simp [Lp56.quadraticAtanhGuarded, Lp56.quadraticAtanh, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hio1, hi1⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hae := fun x (hp : P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) p)
    (ha : I.fnDefined Op1.arctanh (a * x)) =>
    ae.split (c) (a * x) p (n * 2⁻¹) ha (by rwa [show (c) * (1 + -((a * x) ^ 2)) = c +
      (-(a ^ 2 * c)) * x ^ 2 by ring])
  have hm : ∀ᶠ x in 𝓝 t, P.powDefined (1 + -(a * x)) (p + -(n * 2⁻¹)) := (hba.and hbb).mono fun x h
    => by
    have h := (hae x h.1 h.2).1
    rwa [show 1 + -(a * x) = 1 + -(a * x) by ring] at h
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (1 + a * x) (p + n * 2⁻¹) := (hba.and hbb).mono fun x h => by
    have h := (hae x h.1 h.2).2.1
    rwa [show 1 + (a * x) = 1 + a * x by ring] at h
  have hc := (hae t hba.self_of_nhds hbb.self_of_nhds).2.2.1
  have hr := (hae t hba.self_of_nhds hbb.self_of_nhds).2.2.2
  rw [show 2 * (n * 2⁻¹) = n by ring, show (c) * (1 + -((a * t) ^ 2)) = c + (-(a ^ 2 * c)) * t ^ 2
    by ring,
    show 1 + -(a * t) = 1 + -(a * t) by ring, show 1 + (a * t) = 1 + a * t by ring] at hr
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  linear_combination -u * hr

theorem quadraticAtanhGuarded_holdsF_real : Lp56.quadraticAtanhGuarded.HoldsF .real :=
  quadraticAtanhGuarded_holdsF Interp.real PowerExt.real PowerCalc.real ArtanhExp.real InvCalc.real

/-- 7.3.6 #43: rewriting as another integral. -/
private theorem weightedAtanhExpGuarded_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ae : ArtanhExp I P) (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Lp56.weightedAtanhExpGuarded.conditions
      Lp56.weightedAtanhExpGuarded.body Lp56.weightedAtanhExpGuarded.result
      Lp56.weightedAtanhExpGuarded.integrals := by
  intro env hcs t hF
  simp [Lp56.weightedAtanhExpGuarded, Lp56.weightedAtanhExp, CondF, DefinedF, evalF, recEnv]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hi1 := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * (a + b * x)) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * (a + b * x)) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hae := fun x (ha : I.fnDefined Op1.arctanh (c * (a + b * x))) =>
    ae.int (c * (a + b * x)) (n * 2⁻¹) ha
  have he1 (x : 𝕜) : 1 + c * (a + b * x) = 1 + a * c + b * c * x := by ring
  have he2 (x : 𝕜) : 1 + -(c * (a + b * x)) = 1 + (-(a * c)) + (-(b * c * x)) := by ring
  simp only [he1, he2, show 2 * (n * 2⁻¹) = n by ring] at hae
  have hm := hbb.mono fun x h => (hae x h).1
  have hq := hbb.mono fun x h => (hae x h).2.1
  have hw : ∀ᶠ x in 𝓝 t, ¬P.pow (1 + (-(a * c)) + (-(b * c * x))) (n * 2⁻¹) = 0 ∨
      P.powDefined (P.pow (1 + (-(a * c)) + (-(b * c * x))) (n * 2⁻¹)) (-1) :=
    hq.mono fun x h => Or.inl (al.ne_zero _ _ h)
  have hr := (hae t hbb.self_of_nhds).2.2
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rw [hr]
  ring

theorem weightedAtanhExpGuarded_holdsF_real : Lp56.weightedAtanhExpGuarded.HoldsF .real :=
  weightedAtanhExpGuarded_holdsF Interp.real PowerExt.real PowerCalc.real ArtanhExp.real
    InvCalc.real PowerAlg.real

omit [CharZero 𝕜] in
/-- 7.3.6 #43: rewriting as another integral. -/
private theorem expFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" ConstantFactor.expFactor.conditions
      ConstantFactor.expFactor.body ConstantFactor.expFactor.result
      ConstantFactor.expFactor.integrals := by
  intro env hcs t hF
  simp [ConstantFactor.expFactor, ConstantFactor.expTerm, ConstantFactor.onePower,
    LinearParts.affine, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hb00 : b = 0 := by tauto
  simp only [hb00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbc := hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb h1
  have hex0 := fc.exp_ne (n * I.fn Op1.arctanh (c * a))
  generalize I.exp (n * I.fn Op1.arctanh (c * a)) = ex1 at *
  generalize I.fn Op1.arctanh (c * a) = z1 at *
  generalize P.pow (d + e * t) m = W1 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp

theorem expFactor_holdsF_real : ConstantFactor.expFactor.HoldsF .real :=
  expFactor_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem expFactor_holdsF_complex : ConstantFactor.expFactor.HoldsF .complex :=
  expFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 7.3.7 #2: rewriting as another integral. -/
private theorem cothMonomialParts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Lp43HyperRules.cothMonomialParts.conditions
      Lp43HyperRules.cothMonomialParts.body Lp43HyperRules.cothMonomialParts.result
      Lp43HyperRules.cothMonomialParts.integrals := by
  intro env _ t hF
  simp [Lp43HyperRules.cothMonomialParts, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_of_closed_neg_one hbb
    have hbci0 := K.ne_of_closed_neg_one hbci
    have hbaw := al.ne_zero _ _ hba
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (chain (f := fun v => (a + b * P.pow v n)⁻¹)
    (ic.arctanh_at _ hbc.self_of_nhds) ((((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _).fun_inv hbb0))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn Op1.arctanh ((a + b * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(a + b * W2)⁻¹ ^ 2) = (1 + (-(a + b * W2) ^ 2)) * (-((a + b * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(a + b * W2) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a + b * W2) ^ 2) = zW at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp
  subst hz2
  grind

theorem cothMonomialParts_holdsF_real : Lp43HyperRules.cothMonomialParts.HoldsF .real :=
  cothMonomialParts_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem cothMonomialParts_holdsF_complex : Lp43HyperRules.cothMonomialParts.HoldsF .complex :=
  cothMonomialParts_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

/-- 7.3.7 #4: splitting into two integrals. -/
private theorem cothMonomialLogDifference_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (iv : InvValues I) :
    AntiderivRecHoldsF I P "x" Lp42HyperRules.cothMonomialLogDifference.conditions
      Lp42HyperRules.cothMonomialLogDifference.body Lp42HyperRules.cothMonomialLogDifference.result
      Lp42HyperRules.cothMonomialLogDifference.integrals := by
  intro env _ t hF
  simp [Lp42HyperRules.cothMonomialLogDifference, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + (a + b * P.pow x n)⁻¹) := hbc.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + ((a + b * P.pow x n)⁻¹) = 1 + (a + b * P.pow x n)⁻¹ by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a + b * P.pow x n)⁻¹) := hbc.mono fun x h => by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -((a + b * P.pow x n)⁻¹) = 1 + -(a + b * P.pow x n)⁻¹ by ring] at h
  have hlc := (iv.arctanh_ln _ hbc.self_of_nhds).2.2
  have hld : 1 + ((a + b * P.pow t n)⁻¹) = 1 + (a + b * P.pow t n)⁻¹ := by ring
  have hle : 1 + -((a + b * P.pow t n)⁻¹) = 1 + -(a + b * P.pow t n)⁻¹ := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]
  ring

theorem cothMonomialLogDifference_holdsF_real : Lp42HyperRules.cothMonomialLogDifference.HoldsF
  .real :=
  cothMonomialLogDifference_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real
    InvValues.real

theorem cothMonomialLogDifference_holdsF_complex : Lp42HyperRules.cothMonomialLogDifference.HoldsF
  .complex :=
  cothMonomialLogDifference_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    InvCalc.complex InvValues.complex

/-- 7.3.7 #12: rewriting as another integral. -/
private theorem cothPower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Lp54Angle.cothPower.conditions
      Lp54Angle.cothPower.body Lp54Angle.cothPower.result
      Lp54Angle.cothPower.integrals := by
  intro env _ t hF
  simp [Lp54Angle.cothPower, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : (c * (a + b * P.pow x (n))⁻¹)⁻¹ = (a * (c)⁻¹ + b * P.pow x (n) * (c)⁻¹) := by
    rw [mul_inv, inv_inv]; ring
  simp only [hr1] at hF ⊢
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * c⁻¹ + b * P.pow x n * c⁻¹) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a * c⁻¹ + b * P.pow x n * c⁻¹) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rfl

theorem cothPower_holdsF_real : Lp54Angle.cothPower.HoldsF .real :=
  cothPower_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem cothPower_holdsF_complex : Lp54Angle.cothPower.HoldsF .complex :=
  cothPower_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.7 #24: rewriting as another integral. -/
private theorem cothRootRatio_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Lp43HyperRules.cothRootRatio.conditions
      Lp43HyperRules.cothRootRatio.body Lp43HyperRules.cothRootRatio.result
      Lp43HyperRules.cothRootRatio.integrals := by
  intro env hcs t hF
  simp [Lp43HyperRules.cothRootRatio, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩, hbf, hbg⟩ := hF
  obtain ⟨he1, he2⟩ := hcs
  subst he1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne hba.self_of_nhds (K.ne_of_closed_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  obtain ⟨⟨hbca0, hbcb0⟩, hbcc0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf2 := ic.root_sq _ hbf.self_of_nhds
  have hbgu0 := ic.radicand_ne hbf.self_of_nhds (K.ne_of_closed_neg_one hbg.self_of_nhds)
  have hbg0 := K.ne_of_closed_neg_one hbg.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((chain (f := fun v => a + c ^ 2 * v ^ 2) (ic.root _ hba.self_of_nhds hbbu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => d + e * v ^ 2) (ic.root _ hbf.self_of_nhds hbgu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbg0)).fun_mul
    h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbg hbdi h1
  generalize P.pow (I.fn Op1.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) m = W1 at *
  generalize I.fn Op1.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.root (d + e * t ^ 2) 2 = z3 at *
  have hbcc_z2 : z2 ≠ 0 := by
    rintro rfl
    simp at hbcc0
  generalize hz11 : 1 + (-(c * t * z2⁻¹)⁻¹ ^ 2) = z11 at *
  field_simp
  subst hz11
  grind

theorem cothRootRatio_holdsF_real : Lp43HyperRules.cothRootRatio.HoldsF .real :=
  cothRootRatio_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem cothRootRatio_holdsF_complex : Lp43HyperRules.cothRootRatio.HoldsF .complex :=
  cothRootRatio_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.7 #22: closed form. -/
private theorem cothRadicalPowerCorrected_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" Lp42HyperRules.cothRadicalPowerCorrected.conditions
      Lp42HyperRules.cothRadicalPowerCorrected.body Lp42HyperRules.cothRadicalPowerCorrected.result := by
  intro env hcs t hF
  simp [Lp42HyperRules.cothRadicalPowerCorrected, Lp42HyperRules.cothRadicalPower, CondF, DefinedF,
    evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩, hbf, hbg⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne hba.self_of_nhds (K.ne_of_closed_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  obtain ⟨⟨hbca0, hbcb0⟩, hbcc0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf2 := ic.root_sq _ hbf.self_of_nhds
  have hbgu0 := ic.radicand_ne hba.self_of_nhds (K.ne_of_closed_neg_one hbg.self_of_nhds)
  have hbg0 := K.ne_of_closed_neg_one hbg.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.arctanh
    ((c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹)) (m + 1) :=
    hbe.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp' (f := fun v => I.fn Op1.arctanh
    ((c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)⁻¹)) hd1.self_of_nhds
    (chain (f := fun v => (c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)⁻¹)
    (ic.arctanh_at _ hbd.self_of_nhds) ((((hasDerivAt_id' t).const_mul _).fun_mul
    ((chain (f := fun v => a + c ^ 2 * v ^ 2) (ic.root _ hba.self_of_nhds hbgu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbb0)).fun_inv
    (by grind)))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) (m + 1) =
    P.pow (I.fn Op1.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) m *
    (I.fn Op1.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) ^ 1 :=
    K.pow_shift hbe0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbg hbdi hd1 hp1
  generalize P.pow (I.fn Op1.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) (m + 1) = W1
    at *
  generalize P.pow (I.fn Op1.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) m = W2 at *
  generalize I.fn Op1.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  have hbcc_z2 : z2 ≠ 0 := by
    rintro rfl
    simp at hbcc0
  generalize hz11 : 1 + (-(c * t * z2⁻¹)⁻¹ ^ 2) = z11 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz11
  grind

theorem cothRadicalPowerCorrected_holdsF_real : Lp42HyperRules.cothRadicalPowerCorrected.HoldsF
  .real :=
  cothRadicalPowerCorrected_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem cothRadicalPowerCorrected_holdsF_complex : Lp42HyperRules.cothRadicalPowerCorrected.HoldsF
  .complex :=
  cothRadicalPowerCorrected_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- Release 7.3.6 #44 fails at `d = u = 1`, `a = b = c = e = n = p = 0` and `x = 1`: the
integrand contains `x ^ 0`, which is defined, while the result contains `0 ^ 0`, which is not. -/
theorem shiftedAtanhGuarded_counterexample_holdsF_real : ¬Lp56.shiftedAtanhGuarded.HoldsF .real :=
  by
  intro h
  let env : String → ℝ := fun s => if s = "d" ∨ s = "u" then 1 else 0
  have hp (u : ℝ) (hu : u ≠ 0) : PowerExt.real.powDefined u 0 :=
    Or.inr ⟨hu, 0, by simp⟩
  have e2 : PowerExt.real.pow 0 2 = 0 := by rw [PowerCalc.real.pow_two]; simp
  have hcs : ∀ c ∈ Lp56.shiftedAtanhGuarded.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp56.shiftedAtanhGuarded, Lp56.shiftedAtanh, Lp56.constantDenom, Lp56.coefficientGuard,
      CondF, DefinedF, evalF, env, e2]
  have hx0 : ∀ᶠ x in 𝓝 (1 : ℝ), x ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  have ha : Interp.real.fnDefined .arctanh 0 := by simp [Interp.real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp56.shiftedAtanhGuarded.body := by
    filter_upwards [hx0] with x h0
    simp [Lp56.shiftedAtanhGuarded, Lp56.shiftedAtanh, DefinedF, evalF, env, Function.update, hp x
      h0, ha]
  have hI := (((h env hcs 1 hF).2 (fun _ v => evalF Interp.real PowerExt.real
    (Function.update env "x" 1) Lp56.shiftedAtanh.integrals.head!.2 * v) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      exact hasDerivAt_const_mul _)).1).self_of_nhds
  simp [Lp56.shiftedAtanhGuarded, Lp56.shiftedAtanh, DefinedF, evalF, env, recEnv, e2] at hI
  rcases hI with h | ⟨h, -⟩
  · simp at h
  · exact h rfl

/-- Release 7.3.6 #44 fails over `ℂ` at `d = u = 1`, `a = b = c = e = n = p = 0` and `x = 1`: the
integrand contains `x ^ 0`, which is defined, while the result contains `0 ^ 0`, which is not. -/
theorem shiftedAtanhGuarded_counterexample_holdsF_complex : ¬Lp56.shiftedAtanhGuarded.HoldsF
  .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "d" ∨ s = "u" then 1 else 0
  have hp (u : ℂ) (hu : u ≠ 0) : PowerExt.complex.powDefined u 0 :=
    Or.inr ⟨hu, 0, by simp⟩
  have e2 : PowerExt.complex.pow 0 2 = 0 := by rw [PowerCalc.complex.pow_two]; simp
  have hcs : ∀ c ∈ Lp56.shiftedAtanhGuarded.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp56.shiftedAtanhGuarded, Lp56.shiftedAtanh, Lp56.constantDenom, Lp56.coefficientGuard,
      CondF, DefinedF, evalF, env, e2]
  have hx0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  have ha : Interp.complex.fnDefined .arctanh 0 := by simp [Interp.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp56.shiftedAtanhGuarded.body := by
    filter_upwards [hx0] with x h0
    simp [Lp56.shiftedAtanhGuarded, Lp56.shiftedAtanh, DefinedF, evalF, env, Function.update, hp x
      h0, ha]
  have hI := (((h env hcs 1 hF).2 (fun _ v => evalF Interp.complex PowerExt.complex
    (Function.update env "x" 1) Lp56.shiftedAtanh.integrals.head!.2 * v) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      exact hasDerivAt_const_mul _)).1).self_of_nhds
  simp [Lp56.shiftedAtanhGuarded, Lp56.shiftedAtanh, DefinedF, evalF, env, recEnv, e2] at hI
  rcases hI with h | ⟨h, -⟩
  · simp at h
  · exact h rfl

end OSR.Rubi.Section7
