module

public import OSR.Rubi.C4.S4_1_2_3.Stated3
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi.S4_1_2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 4.1.2.3 #4, over ℝ. -/
theorem rule4_v2fractional_real :
    CRule.HoldsFX rule4.heads rule4 .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hdc, hab, hb, a0, f0, c0, -⟩ := hcs
  subst hdc
  have hab0 : 0 < a + b := by linarith [(abs_lt.1 ((sq_lt_sq.1 hab).trans_eq (abs_of_pos hb))).1]
  obtain ⟨h1, h2, h3⟩ := hF
  have hS : ∀ᶠ v in 𝓝 t, 0 < Real.sin (e + f * v) := h3.mono fun v hv =>
    pos_of_sqrt_ne (left_ne_zero_of_mul (ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2))
  have h : ∀ᶠ v in 𝓝 t, 0 < Real.sin (e + f * v) ∧ 0 < a + b * Real.sin (e + f * v) := by
    filter_upwards [hS, h1.eventually_nhds] with v p1 p2
    refine ⟨p1, ?_⟩
    by_cases hc : Real.cos (e + f * v) = 0
    · have h4 : Real.sin (e + f * v) = 1 := by
        have := Real.sin_sq_add_cos_sq (e + f * v)
        rw [hc] at this; nlinarith
      rw [h4]; linarith
    · have du : HasDerivAt (fun v => e + f * v) f v := by
        simpa using ((hasDerivAt_id v).const_mul f).const_add e
      exact pos_of_nonneg_nhds (f := fun v => a + b * Real.sin (e + f * v)) ((du.sin.const_mul b).const_add a)
        (mul_ne_zero hb.ne' (mul_ne_zero hc f0)) p2
  have o1 : ∀ v, 0 < Real.sin (e + f * v) → 0 < 1 * Real.sin (e + f * v) := fun v h => by
    rwa [one_mul]
  have hl := h.mono fun v hv => arcsinCos_bound (.inl rfl) (o1 v hv.1)
  have hdF := h.mono fun v hv => arcsinCos_dom (a := a) (b := b) (.inl rfl) (o1 v hv.1) hab0
    (by rw [one_mul]; exact hv.2)
  have dg := hasDerivAt_arcsinCos (.inl rfl) (o1 t h.self_of_nhds.1)
  have hS := arcsinCos_param (a := a) (b := b) (.inl rfl) (o1 t h.self_of_nhds.1) hab0
  simp only [one_mul] at hl hdF dg hS
  have hl1 := hl.mono fun v hv => hv.1
  have hl2 := hl.mono fun v hv => hv.2
  have hdE := hdF.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  have h' := h.mono fun v hv => (⟨hv, by linarith [hv.1]⟩ : _ ∧ 0 < 1 + Real.sin (e + f * v))
  obtain ⟨pS, pA⟩ := h.self_of_nhds
  have p1 : 0 < 1 + Real.sin (e + f * t) := by linarith
  refine ⟨by ell_dom h', ?_⟩
  refine ((ampE (g := fun v => Real.arcsin (Real.cos (e + f * v) * (1 + Real.sin (e + f * v))⁻¹))
    dg hS).const_mul
    (-(√(a + b) * (f⁻¹ * d⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by dsimp only; ring)
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_mul hab0.le]
  have q1 := Real.sq_sqrt p1.le
  have r1 := Real.sqrt_pos.2 p1
  have r2 := Real.sqrt_pos.2 pS
  have r3 := Real.sqrt_pos.2 pA
  have r4 := Real.sqrt_pos.2 hab0
  rw [show d + d * Real.sin (e + f * t) = d * (1 + Real.sin (e + f * t)) by ring]
  nth_rw 1 [← q1]
  generalize √(a + b * Real.sin (e + f * t)) = Y at *
  generalize √(a + b) = Z at *
  generalize √(1 + Real.sin (e + f * t)) = X at *
  field_simp
  rw [Real.sqrt_sq r1.le, ← sq, q1]

/-- RUBI 4.1.2.3 #5 for `c d g > 0` and `a + b d/c > 0`, over ℝ. -/
theorem rule5_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule5_nondegenerate.heads rule5_nondegenerate .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule5_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨-, -, hcd, a0, b0, f0, g0, c0, d0, hg, -, hb⟩ := hcs
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ d = σ * c := by
    have : (c - d) * (c + d) = 0 := by linear_combination hcd
    rcases mul_eq_zero.1 this with h | h
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have hs2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  replace hb : 0 < a + b * σ := by
    rwa [show a + b * (σ * c) * c⁻¹ = a + b * σ by field_simp] at hb
  replace hg : 0 < σ * g := by
    rw [show c * (σ * c) * g = c ^ 2 * (σ * g) by ring] at hg
    exact pos_of_mul_pos_right hg (sq_nonneg c)
  have eg : ∀ u, g * Real.sin u = σ * g * (σ * Real.sin u) := fun u => by
    linear_combination (-(g * Real.sin u)) * hs2
  have ec : ∀ u, c + σ * c * Real.sin u = c * (1 + σ * Real.sin u) := fun u => by ring
  have eb : ∀ u, a + b * Real.sin u = a + b * σ * (σ * Real.sin u) := fun u => by
    linear_combination (-(b * Real.sin u)) * hs2
  obtain ⟨h1, h2, h3⟩ := hF
  have hS : ∀ᶠ v in 𝓝 t, 0 < σ * Real.sin (e + f * v) := h3.mono fun v hv => by
    have := pos_of_sqrt_ne (left_ne_zero_of_mul (ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2))
    rw [eg] at this
    exact pos_of_mul_pos_right this hg.le
  have h : ∀ᶠ v in 𝓝 t, 0 < σ * Real.sin (e + f * v) ∧
      0 < a + b * σ * (σ * Real.sin (e + f * v)) := by
    filter_upwards [hS, h1.eventually_nhds] with v p1 p2
    refine ⟨p1, ?_⟩
    rw [← eb]
    by_cases hc : Real.cos (e + f * v) = 0
    · have h4 : σ * Real.sin (e + f * v) = 1 := by
        have h5 := Real.sin_sq_add_cos_sq (e + f * v)
        have h6 : (σ * Real.sin (e + f * v)) ^ 2 = 1 := by
          rw [mul_pow, hs2]; rw [hc] at h5; linarith
        nlinarith
      rw [eb, h4]; linarith
    · have du : HasDerivAt (fun v => e + f * v) f v := by
        simpa using ((hasDerivAt_id v).const_mul f).const_add e
      exact pos_of_nonneg_nhds (f := fun v => a + b * Real.sin (e + f * v))
        ((du.sin.const_mul b).const_add a) (mul_ne_zero b0 (mul_ne_zero hc f0)) p2
  have hl1 := h.mono fun v hv => (arcsinCos_bound hσ hv.1).1
  have hl2 := h.mono fun v hv => (arcsinCos_bound hσ hv.1).2
  have hdE := h.mono fun v hv =>
    (Or.inr (arcsinCos_dom hσ hv.1 hb hv.2) : Heads.RealEllipticEDomain _ _)
  obtain ⟨pS, pA⟩ := h.self_of_nhds
  have dg := hasDerivAt_arcsinCos hσ pS
  have hS' := arcsinCos_param hσ pS hb
  have p1 : 0 < 1 + σ * Real.sin (e + f * t) := by linarith
  have e0 : a * c + b * (σ * c) = (a + b * σ) * c := by ring
  have e1 : ∀ v, 0 < σ * Real.sin (e + f * v) → σ * c * Real.sin (e + f * v) *
      (c * (1 + σ * Real.sin (e + f * v)))⁻¹ =
      σ * Real.sin (e + f * v) / (1 + σ * Real.sin (e + f * v)) := fun v hv => by
    have : 0 < 1 + σ * Real.sin (e + f * v) := by linarith
    field_simp
  have e2 : ∀ v, 0 < σ * Real.sin (e + f * v) → c ^ 2 * (a + b * σ * (σ * Real.sin (e + f * v))) *
      ((c * (1 + σ * Real.sin (e + f * v)))⁻¹ * ((a + b * σ) * c)⁻¹) =
      (a + b * σ * (σ * Real.sin (e + f * v))) /
        ((a + b * σ) * (1 + σ * Real.sin (e + f * v))) := fun v hv => by
    have : 0 < 1 + σ * Real.sin (e + f * v) := by linarith
    field_simp
  have e3 : ∀ s, c * Real.cos s * (c * (1 + σ * Real.sin s))⁻¹ =
      Real.cos s * (1 + σ * Real.sin s)⁻¹ := fun s => by
    rw [mul_inv]; field_simp
  have e5 : b * c + a * (σ * c) = (a + b * σ) * (σ * c) := by linear_combination (-(b * c)) * hs2
  have e4 : (b * c + -(a * (σ * c))) * ((a + b * σ) * (σ * c))⁻¹ = (b * σ + -a) * (a + b * σ)⁻¹ := by
    field_simp; linear_combination (-b) * hs2
  simp only [eg, ec, eb, e0, e3, e5, e4] at *
  have h' := h.mono fun v hv => by
    have k1 : 0 < 1 + σ * Real.sin (e + f * v) := by linarith [hv.1]
    exact (⟨hv.1, hv.2, k1, by rw [e1 v hv.1]; exact (div_pos hv.1 k1).le, by
      rw [e2 v hv.1]; exact div_pos hv.2 (mul_pos hb k1)⟩ : _ ∧ _ ∧ _ ∧ 0 ≤ σ * c * Real.sin (e + f * v) *
      (c * (1 + σ * Real.sin (e + f * v)))⁻¹ ∧ 0 < c ^ 2 * (a + b * σ * (σ * Real.sin (e + f * v))) *
      ((c * (1 + σ * Real.sin (e + f * v)))⁻¹ * ((a + b * σ) * c)⁻¹))
  refine ⟨by ell_dom h', ?_⟩
  refine (((ampE (g := fun v => Real.arcsin (Real.cos (e + f * v) *
    (1 + σ * Real.sin (e + f * v))⁻¹)) dg hS').const_mul
      (-(√(a + b * σ) * ((√(σ * g))⁻¹ * (f⁻¹ * (σ * c)⁻¹))))).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have p2 : 0 < 1 + σ * Real.sin (e + f * v) := by linarith [hv.1]
    rw [e1 v hv.1, e2 v hv.1, Real.sqrt_div hv.1.le, Real.sqrt_div hv.2.le, Real.sqrt_mul hg.le,
      Real.sqrt_mul hb.le]
    have r1 := Real.sqrt_pos.2 hv.1
    have r2 := Real.sqrt_pos.2 hv.2
    have r3 := Real.sqrt_pos.2 p2
    have r4 := Real.sqrt_pos.2 hb
    have r5 := Real.sqrt_pos.2 hg
    generalize √(a + b * σ * (σ * Real.sin (e + f * v))) = Y at *
    generalize Heads.realEllipticE _ _ = Z
    field_simp
  · rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_mul hb.le,
      Real.sqrt_mul hg.le]
    have q1 := Real.sq_sqrt p1.le
    have r1 := Real.sqrt_pos.2 pS
    have r2 := Real.sqrt_pos.2 pA
    have r3 := Real.sqrt_pos.2 p1
    have r4 := Real.sqrt_pos.2 hb
    have r5 := Real.sqrt_pos.2 hg
    rw [mul_inv c]
    nth_rw 3 [← q1]
    generalize √(1 + σ * Real.sin (e + f * t)) = X at *
    generalize √(a + b * σ * (σ * Real.sin (e + f * t))) = Y at *
    field_simp

end

section slit

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

/-- RUBI 4.1.2.3 #4 for real `a`, over ℝ. -/
theorem rule4_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule4_nondegenerate.heads rule4_nondegenerate .real :=
  ⟨rule4_v2fractional_real.1, fun E hE env hcs => rule4_v2fractional_real.2 E hE env fun _ m =>
    hcs _ (List.mem_append_left [_] m)⟩

/-- RUBI 4.1.2.3 #4 for real `a`, in any interpretation with these laws. -/
theorem rule4_nondegenerate_slit_holdsF [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerCalc I P)
    (R : EllipticRoot I P)
    (C : EllipticCalc I F E DF DE) (S : PosCalc I) (T : SlitCalc I) (rd : ReadsE I E DE)
      (Rs : RootSub I)
    (Sn : ∀ z, HasStrictDerivAt I.sin (I.cos z) z) :
    AntiderivHoldsUnderF I P "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
      rule4_nondegenerate.result := by
  intro env hcs t hF
  simp [rule4_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨rfl, hab, hβ, a0, f0, c0, -, ha⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have b0 := (R.pos _ hβ).2
  obtain ⟨p1, p2⟩ := T.abs a b ha hβ (by rwa [sub_eq_add_neg])
  have h : ∀ᶠ v in 𝓝 t, RootOK I (1 * I.sin (e + f * v)) ∧
      RootOK I (a + b * (1 * I.sin (e + f * v))) := by
    filter_upwards [h1.eventually_nhds, h2, h3] with v g1 g2 g3
    have g3 : I.root (I.sin (e + f * v)) 2 * (d + d * I.sin (e + f * v)) ≠ 0 :=
      K.ne_of_closed_neg_one (by simpa using g3)
    simp only [one_mul]
    refine ⟨.of_ne R g2 (left_ne_zero_of_mul g3), g1.self_of_nhds, fun hA => ?_⟩
    have du : HasStrictDerivAt (fun v => e + f * v) f v := by
      simpa using ((hasStrictDerivAt_id v).const_mul f).const_add e
    refine R.radicand_ne (f := fun v => a + b * I.sin (e + f * v))
      ((((Sn _).comp v du).const_mul b).const_add a) (mul_ne_zero b0 (mul_ne_zero ?_ f0)) g1 hA
    -- where the cosine is zero, the radicand is `a + b` or `a - b`
    intro hc
    have hq := C.sq (e + f * v)
    rw [hc] at hq
    have : (I.sin (e + f * v) - 1) * (I.sin (e + f * v) + 1) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 this with h | h
    · exact (R.pos _ p1).2 (by linear_combination hA - b * h)
    · exact (R.pos _ p2).2 (by linear_combination -hA + b * h)
  have g := h.mono fun v hv => T.sine_data (β := b) (f := f) (e := e) (d := 1) C R S Rs (one_pow 2)
    hβ p1 p2 hv.1 hv.2
  simp only [one_mul, mul_one] at g h
  obtain ⟨g1, g2, g3⟩ := C.arcsinE (g.mono fun v hv => hv.2.1.1) (g.mono fun v hv => hv.2.2.1.1)
    g.self_of_nhds.2.2.2
  obtain ⟨q1, ⟨-, q2⟩, ⟨-, q3⟩, -⟩ := g.self_of_nhds
  rw [q2, q3] at g3
  have k0 := (RootOK.of_pos R p1).ne R
  refine ⟨⟨⟨(R.pos _ p1).1, .inl ⟨c0, f0⟩⟩, ⟨⟨g.mono fun v hv => .inl hv.1.2, g1⟩,
    .inl (R.pos _ p1).2⟩, g2⟩, ((g3.const_mul (-(I.root (a + b) 2 * (f⁻¹ * d⁻¹)))).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun v => by dsimp only; ring)⟩
  have k1 := q1.ne R
  have k2 := h.self_of_nhds.1.ne R
  have k3 := h.self_of_nhds.2.ne R
  have k4 := q1.2
  have k6 := (RootOK.of_pos R T.two_pos).ne R
  rw [show d + d * I.sin (e + f * t) = d * (1 + I.sin (e + f * t)) by ring]
  generalize 1 + I.sin (e + f * t) = z at *
  generalize I.root z 2 = Z at *
  generalize I.root (I.sin (e + f * t)) 2 = X at *
  generalize I.root (a + b * I.sin (e + f * t)) 2 = Y at *
  generalize I.root (a + b) 2 = W at *
  generalize I.root 2 2 = q at *
  field_simp

/-- RUBI 4.1.2.3 #4 for real `a`, over ℂ. -/
theorem rule4_nondegenerate_v2fractional_complex : CRule.HoldsFX rule4_nondegenerate.heads
    rule4_nondegenerate .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule4_nondegenerate_slit_holdsF
    (PowerCalc.complexWith E)
    (EllipticRoot.complex E) (EllipticCalc.complex E) (PosCalc.complex E) (SlitCalc.complex E)
    (ReadsE.complex hE) (RootSub.complex E)
    fun z => Complex.hasStrictDerivAt_sin z⟩

end slit

end OSR.Rubi.S4_1_2_3
