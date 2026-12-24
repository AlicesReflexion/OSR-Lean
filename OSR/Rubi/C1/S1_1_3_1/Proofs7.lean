module

public import OSR.Rubi.C1.S1_1_3_1.Stated3
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SlitRoots
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi.S1_1_3_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.1.3.1 #59, over ℝ. -/
theorem rule23_v2fractional_real :
    CRule.HoldsFX rule23.heads rule23 .real := by
  refine ⟨ellipticF_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule23, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (4 * b * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 4 from funext fun v => (hA v).symm]
    exact (((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _ |>.congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨⟨-, hba⟩, a0, b0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_of_neg_one_real hv id)
  have pA := h.self_of_nhds
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hb : b < 0 := by
      have := mul_neg_of_pos_of_neg hba ha
      rwa [inv_mul_cancel_right₀ a0] at this
    have := hA t; nlinarith [sq_nonneg (t ^ 2)]
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := quarter_real (E := E) hba
  simp only [hqe] at *
  have e : ∀ v, A v = a * ((1 + (q * v) ^ 2) ^ 2 - 4 * 2⁻¹ * (q * v) ^ 2) := fun v => by
    rw [← hA, show b = a * q ^ 4 by rw [hq4]; field_simp]; ring
  have hs := h.mono fun v hv => (two_arctan_factor (q := q) ha hv).1
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (2 * Real.arctan (q * v)) 2⁻¹ :=
    .of_forall fun v => Heads.realEllipticDomain_of_lt_one (by norm_num) _
  refine ⟨by ell_dom h, ?_⟩
  refine (((two_arctan_F ha pA (by norm_num) (e t)).const_mul (2 * q * √a)⁻¹).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(two_arctan_factor ha hv).2]
    have := Real.sqrt_pos.2 hv
    field_simp
  · field_simp

/-- Rubi 4.17.3.0 1.1.3.1 #24, over ℝ. -/
theorem rule24_v2fractional_real :
    CRule.HoldsFX rule24.heads rule24 .real := by
  refine ⟨ellipticF_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule24, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (4 * b * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 4 from funext fun v => (hA v).symm]
    exact (((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _ |>.congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hr, ha, b0⟩ := hcs
  have hba : b * a⁻¹ < 0 :=
    neg_pos.1 (Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr.2)))
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_of_neg_one_real hv id)
  have pA := h.self_of_nhds
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := quarter_real (E := E) (neg_pos.2 hba)
  simp only [hqe] at *
  have hb : b = -a * q ^ 4 := by rw [hq4]; field_simp
  have e : ∀ v, A v = a * ((1 - (q * v) ^ 2) * (1 - -1 * (q * v) ^ 2)) := fun v => by
    rw [← hA, hb]; ring
  have p2 : ∀ v, 0 < 1 - -1 * (q * v) ^ 2 := fun v => by
    rw [neg_one_mul, sub_neg_eq_add]; positivity
  have p1 : ∀ v, 0 < A v → 0 < 1 - (q * v) ^ 2 := fun v hv => by
    rw [e] at hv
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hv ha.le) (p2 v).le
  have hle := h.mono fun v hv => abs_le_of_sq rfl (p1 v hv).le
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arcsin (q * v)) (-1) :=
    hle.mono fun v hv => arcsin_dom hv.1 hv.2 (p2 v)
  have dq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  have dF := ampF (g := fun v => Real.arcsin (q * v)) hdm.self_of_nhds (hasDerivAt_arcsin_of_sq (w := fun v => q * v) dq rfl (p1 t pA))
    (by rw [Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds])
  refine ⟨by ell_dom h, (dF.const_mul _).congr_deriv ?_⟩
  rw [e, Real.sqrt_mul ha.le, Real.sqrt_mul (p1 t pA).le]
  field_simp

/-- RUBI 1.1.3.1 #22, over ℝ. -/
theorem listRule22_v2fractional_real :
    CRule.HoldsFX listRule22.heads listRule22 .real := by
  refine ⟨ellipticF_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [listRule22, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (4 * b * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 4 from funext fun v => (hA v).symm]
    exact (((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _ |>.congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨⟨-, hba⟩, ha, b0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_of_neg_one_real hv id)
  have pA := h.self_of_nhds
  have hb : 0 < -b := by
    have := mul_neg_of_neg_of_pos hba ha
    rw [inv_mul_cancel_right₀ ha.ne'] at this; linarith
  obtain ⟨hqd, q1, hq1, hq14, hqe1⟩ := quarter_real (E := E) hb
  obtain ⟨hpd, p, hp, hp4, hpe⟩ := quarter_real (E := E) ha
  simp only [hqe1, hpe, mul_right_comm q1 _ p⁻¹] at *
  have hs : √a = p ^ 2 := by rw [← hp4, show p ^ 4 = (p ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hq : 0 < q1 * p⁻¹ := by positivity
  generalize hq' : q1 * p⁻¹ = q at *
  have hb : b = -a * q ^ 4 := by rw [← hq', ← hp4]; field_simp; linarith
  have e : ∀ v, A v = a * ((1 - (q * v) ^ 2) * (1 - -1 * (q * v) ^ 2)) := fun v => by
    rw [← hA, hb]; ring
  have p2 : ∀ v, 0 < 1 - -1 * (q * v) ^ 2 := fun v => by
    rw [neg_one_mul, sub_neg_eq_add]; positivity
  have p1 : ∀ v, 0 < A v → 0 < 1 - (q * v) ^ 2 := fun v hv => by
    rw [e] at hv
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hv ha.le) (p2 v).le
  have hle := h.mono fun v hv => abs_le_of_sq rfl (p1 v hv).le
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arcsin (q * v)) (-1) :=
    hle.mono fun v hv => arcsin_dom hv.1 hv.2 (p2 v)
  have dq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  have dF := ampF (g := fun v => Real.arcsin (q * v)) hdm.self_of_nhds (hasDerivAt_arcsin_of_sq (w := fun v => q * v) dq rfl (p1 t pA))
    (by rw [Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds])
  refine ⟨by ell_dom h, (dF.mul_const _).congr_deriv ?_⟩
  rw [e, Real.sqrt_mul ha.le, Real.sqrt_mul (p1 t pA).le, hs, ← hq']
  have := Real.sqrt_pos.2 (p1 t pA)
  have := Real.sqrt_pos.2 (p2 t)
  rw [← hq'] at *
  field_simp

end

section slit

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

/-- Rubi 4.17.3.0 1.1.3.1 #24, in any interpretation with these laws. -/
theorem rule24_slit_holdsF [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerCalc I P) (R : EllipticRoot I P)
    (C : EllipticCalc I F E DF DE) (T : SlitCalc I) (rd : ReadsF I F DF)
    (A : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule24.conditions rule24.body rule24.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rule24, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one,
      pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨⟨-, hr1⟩, hr2⟩, ha, b0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have a0 := (R.pos _ ha).2
  -- the only use of `√(-b/a) ≠ 0`: the fourth root of `-b/a` is defined
  have hr : RootOK I (-(b * a⁻¹)) := .of_ne R hr1 hr2
  obtain ⟨q, q0, -, -, -, hq, hn⟩ := R.quarters A hr.1 hr.2
  have hq1 := hn 1
  have hd := R.defined _ 4⁻¹ hr.1 hr.2
  simp only [Int.cast_one, one_mul, zpow_one] at hq1
  simp only [hq1]
  have hb : b = -(a * q ^ 4) := by rw [← hq]; field_simp
  have k2 := (RootOK.of_pos R ha).ne R
  have h : ∀ᶠ v in 𝓝 t, RootOK I (1 - (q * v) ^ 2) ∧ RootOK I (1 - -1 * (q * v) ^ 2) ∧
      I.root (a + b * v ^ 4) 2 =
        I.root a 2 * (I.root (1 - (q * v) ^ 2) 2 * I.root (1 - -1 * (q * v) ^ 2) 2) := by
    filter_upwards [h1, h2] with v g1 g2
    obtain ⟨g3, g4⟩ := RootOK.of_mul R ha
      (show a + b * v ^ 4 = a * ((1 - 1 * (q * v) ^ 2) * (1 + 1 * (q * v) ^ 2)) by rw [hb]; ring)
      (.of_ne R g1 (K.ne_of_closed_neg_one (by simpa using g2)))
    obtain ⟨g5, g6, g7⟩ := T.mul 1 1 _ R.one_pos R.one_pos g3
    rw [g4, g7]
    simp only [one_mul, neg_mul, sub_neg_eq_add] at g5 g6 ⊢
    exact ⟨g5, g6, trivial⟩
  obtain ⟨g1, g2, g3⟩ := C.arcsinF (w := fun v => q * v) (t := t) (h.mono fun v hv => hv.1)
    (h.mono fun v hv => hv.2.1) ((hasDerivAt_id' t).const_mul q)
  obtain ⟨o1, o2, o3⟩ := h.self_of_nhds
  have m1 := o1.ne R
  have m2 := o2.ne R
  refine ⟨⟨⟨⟨(R.pos _ ha).1, .inl a0, .inr hd⟩, .inl ⟨k2, q0⟩⟩, ⟨⟨.inl a0, .inr hd⟩, g1⟩, g2⟩,
    (g3.const_mul _).congr_deriv ?_⟩
  rw [o3]; field_simp

/-- Rubi 4.17.3.0 1.1.3.1 #24, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule24_slit_holdsF (PowerCalc.complexWith E)
    (EllipticRoot.complex E) (EllipticCalc.complex E) (SlitCalc.complex E)
    (ReadsF.complex hE) (PowerAlg.complexWith E)⟩

end slit

end OSR.Rubi.S1_1_3_1
