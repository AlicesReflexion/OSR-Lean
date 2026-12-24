module

public import OSR.Rubi.C3.S3_1_3.Stated
public import OSR.Rubi.C3.S3_1_3.Stated5
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticRoot
public import OSR.Toolkit.LogarithmParts
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: integration by parts with a logarithm -/

namespace OSR.Rubi.S3_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0, 3.1.3 #7, off the branch cuts. -/
theorem rule7_v2fractional_complex : rule7.HoldsFX rule7.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule7.heads])
    (fun _ _ => cutThin_add (by decide) fun env hcs t hF => by
      simp [rule7, CondF, DefinedF, evalF, (PowerCalc.complexWith _).pow_neg_one] at hcs ⊢
      exact ⟨.inl hcs.2.2.1, ((Varies.var t).const_mul (mul_ne_zero hcs.2.2.2 (inv_ne_zero hcs.2.2.1))
        |>.const_add 1).congr fun v => by ring⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule7, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
    obtain ⟨hc, hn, hd, he⟩ := hcs
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl hd, h.2.1⟩, h.1.1.1, ?_⟩, .inl (K.ne_zero _ _ h.1.1.1.1)⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl hd, h.2.1⟩, h.1.1⟩, .inl he⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2
      have ht := K.ne_zero _ _ h.1.1.1.1
      have hY : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * d⁻¹) t :=
        ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have hl := L.ln _ h.2.1
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := e⁻¹) (B := -(b * n * p * e⁻¹)) hl hY
        (deriv_add_ln_pow K L a b h.1.1.1.1 h.1.1.1.2) h.1.1.2 hΦ (by ring)) (fun v => by ring) ?_
      have h1 : 1 + e * t * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      have h2 : e⁻¹ * (e * d⁻¹ / (1 + e * t * d⁻¹)) = (d + e * t)⁻¹ := by field_simp
      rw [← mul_assoc, h2, mul_comm]

/-- Rubi 4.17.3.0, 3.1.3 #7, with `ln|·|` over ℝ. -/
theorem rule7_real_form_v2fractional_real : rule7_real_form.HoldsFX rule7_real_form.heads .real :=
  ⟨by simp [Supported, rule7_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule7_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
    obtain ⟨hc, hn, hd, he⟩ := hcs
    have hy : ∀ v : ℝ, d + e * v ≠ 0 → 1 + e * v * d⁻¹ ≠ 0 := fun v h h2 => h (by
      field_simp at h2
      linear_combination h2)
    refine ⟨hF.mono fun v h => ⟨⟨⟨.inl hd, hy _ (ne_zero_of_or K h.2)⟩, h.1.1, ?_⟩, .inl (K.ne_zero _ _ h.1.1.1)⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl hd, hy _ (ne_zero_of_or K h.2)⟩, h.1⟩, .inl he⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2
      have ht := K.ne_zero _ _ h.1.1.1
      have hY : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * d⁻¹) t :=
        ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have hl := Real.hasDerivAt_log (hy _ h0)
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := e⁻¹) (B := -(b * n * p * e⁻¹)) hl hY
        (deriv_add_ln_pow K L a b h.1.1.1 h.1.1.2) h.1.2 hΦ (by ring)) (fun v => by ring) ?_
      have h1 : 1 + e * t * d⁻¹ ≠ 0 := hy _ h0
      have h2 : e⁻¹ * (e * d⁻¹ / (1 + e * t * d⁻¹)) = (d + e * t)⁻¹ := by field_simp
      rw [← mul_assoc, h2, mul_comm]⟩

/-- RUBI 3.1.3 #4, off the branch cuts. -/
theorem rule7_listRule4_v2fractional_complex : rule7_listRule4.HoldsFX rule7_listRule4.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule7_listRule4.heads])
    (fun _ _ => cutThin_add (by decide) fun env hcs t hF => by
      simp [rule7_listRule4, CondF, DefinedF, evalF, (PowerCalc.complexWith _).pow_neg_one] at hcs ⊢
      exact ⟨.inl hcs.2.2.1, ((Varies.var t).const_mul (mul_ne_zero hcs.2.2.2 (inv_ne_zero hcs.2.2.1))
        |>.const_add 1).congr fun v => by ring⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule7_listRule4, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
    obtain ⟨hc, hn, hd, he⟩ := hcs
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl hd, h.2.1⟩, h.1.1.1, ?_⟩, .inl (K.ne_zero _ _ h.1.1.1.1)⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl hd, h.2.1⟩, h.1.1⟩, .inl he⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2
      have ht := K.ne_zero _ _ h.1.1.1.1
      have hY : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * d⁻¹) t :=
        ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have hl := L.ln _ h.2.1
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := e⁻¹) (B := -(b * n * p * e⁻¹)) hl hY
        (deriv_add_ln_pow K L a b h.1.1.1.1 h.1.1.1.2) h.1.1.2 hΦ (by ring)) (fun v => by ring) ?_
      have h1 : 1 + e * t * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      have h2 : e⁻¹ * (e * d⁻¹ / (1 + e * t * d⁻¹)) = (d + e * t)⁻¹ := by field_simp
      rw [← mul_assoc, h2, mul_comm]

/-- RUBI 3.1.3 #4, with `ln|·|` over ℝ. -/
theorem rule7_listRule4_real_form_v2fractional_real : rule7_listRule4_real_form.HoldsFX rule7_listRule4_real_form.heads .real :=
  ⟨by simp [Supported, rule7_listRule4_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule7_listRule4_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
    obtain ⟨hc, hn, hd, he⟩ := hcs
    have hy : ∀ v : ℝ, d + e * v ≠ 0 → 1 + e * v * d⁻¹ ≠ 0 := fun v h h2 => h (by
      field_simp at h2
      linear_combination h2)
    refine ⟨hF.mono fun v h => ⟨⟨⟨.inl hd, hy _ (ne_zero_of_or K h.2)⟩, h.1.1, ?_⟩, .inl (K.ne_zero _ _ h.1.1.1)⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl hd, hy _ (ne_zero_of_or K h.2)⟩, h.1⟩, .inl he⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2
      have ht := K.ne_zero _ _ h.1.1.1
      have hY : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * d⁻¹) t :=
        ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have hl := Real.hasDerivAt_log (hy _ h0)
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := e⁻¹) (B := -(b * n * p * e⁻¹)) hl hY
        (deriv_add_ln_pow K L a b h.1.1.1 h.1.1.2) h.1.2 hΦ (by ring)) (fun v => by ring) ?_
      have h1 : 1 + e * t * d⁻¹ ≠ 0 := hy _ h0
      have h2 : e⁻¹ * (e * d⁻¹ / (1 + e * t * d⁻¹)) = (d + e * t)⁻¹ := by field_simp
      rw [← mul_assoc, h2, mul_comm]⟩

/-- RUBI 3.1.3 #3, off the branch cut of `ln(d + e x)`. -/
theorem rule6_v2fractional_complex : rule6.HoldsFX rule6.heads .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ => ⟨cutThin_of_varies fun env hcs t hF e he => by
      simp only [rule6, List.mem_singleton] at he
      subst he
      have hk : ¬env "e" = 0 := by
        have := hcs _ (List.mem_singleton_self _)
        intro h
        simp [CondF, DefinedF, evalF, h] at this
        exact (PowerCalc.complexWith E).ne_zero _ _ this.1 rfl
      exact ⟨.of_forall fun v => by simp [DefinedF], ((Varies.var t).const_mul hk).const_add (env "d")⟩,
    antiderivRecHoldsF_cutAway half_complex fun env hcs t hF => by
    have K := PowerCalc.complexWith E
    simp [rule6, CRule.offCut, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and,
      -mul_inv_rev, -neg_mul] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    obtain ⟨he, hk⟩ := hcs
    have he := ne_zero_of_or K he
    have hk0 : -1 * c * d * e⁻¹ ≠ 0 := (EllipticRoot.complex E).pos _ hk |>.2
    have hd : d ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hk0)
    have hx : ∀ v : ℂ, c * v ≠ 0 → -1 * e * v * d⁻¹ ≠ 0 := fun v h => by
      simp [he, hd, right_ne_zero_of_mul h]
    refine ⟨hF.mono fun v h => ⟨⟨.inl hd, hx v h.1.1⟩, h.1.2⟩, fun Φ hΦ =>
      ⟨hF.mono fun v h => ⟨⟨⟨.inl he, hk0⟩, ne_zero_of_or K h.1.2⟩, .inl he⟩, ?_⟩⟩
    have h := hF.self_of_nhds
    have h0 := ne_zero_of_or K h.1.2
    have hY : HasDerivAt (fun v => d + e * v) e t :=
      (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
    have hm := ln_pos_mul_complex E _ _ hk (hx t h.1.1)
    rw [show -1 * c * d * e⁻¹ * (-1 * e * t * d⁻¹) = c * t by field_simp] at hm
    refine hasDerivAt_form ((((Complex.hasDerivAt_log h.2).comp t hY).const_mul
      ((a + b * (Interp.complex.withExt E).ln (-1 * c * d * e⁻¹)) * e⁻¹)).add (hΦ.const_mul b))
      (fun v => by
        change _ = _ * Complex.log (d + e * v) + _
        change _ * Complex.log (d + e * v) * _ + _ = _
        ring) ?_
    rw [hm]
    field_simp
    ring⟩⟩

/-- RUBI 3.1.3 #3 with `ln|·|`, over ℝ. -/
theorem rule6_real_form_v2fractional_real : rule6_real_form.HoldsFX rule6_real_form.heads .real :=
  ⟨by simp [Supported, rule6_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule6_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev, -neg_mul] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    obtain ⟨hc, hd, he⟩ := hcs
    have hk : -1 * c * d * e⁻¹ ≠ 0 := by simp [hc, hd, he]
    have hx : ∀ v : ℝ, (Interp.real.withExt E).lnDefined (c * v) → -1 * e * v * d⁻¹ ≠ 0 := fun v h => by
      simp [he, hd, right_ne_zero_of_mul (L.ln_ne _ h)]
    refine ⟨hF.mono fun v h => ⟨⟨.inl hd, hx v h.1⟩, h.2⟩, fun Φ hΦ =>
      ⟨hF.mono fun v h => ⟨⟨⟨.inl he, hk⟩, ne_zero_of_or K h.2⟩, .inl he⟩, ?_⟩⟩
    have h := hF.self_of_nhds
    have h0 := ne_zero_of_or K h.2
    have hY : HasDerivAt (fun v => d + e * v) e t :=
      (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
    have hm : Real.log (c * t) = Real.log (-1 * c * d * e⁻¹) + Real.log (-1 * e * t * d⁻¹) := by
      rw [← Real.log_mul hk (hx t h.1)]
      congr 1
      field_simp
    refine ((((((Real.hasDerivAt_log h0).comp t hY)).const_mul (a + b * Real.log (-1 * c * d * e⁻¹))).mul_const
      e⁻¹).add (hΦ.const_mul b)).congr_deriv ?_
    change _ = (a + b * Real.log (c * t)) * (d + e * t)⁻¹
    rw [hm]
    field_simp
    ring⟩

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 3.1.3 #11, where the logarithm of the integrand is differentiable. -/
theorem rule15_holdsF (K : PowerCalc I P) (L : LogCalc I) (Q : InvCalc I) (R : EllipticRoot I P)
    (h1 : ∀ u, I.rootDefined (1 + u ^ 2) 2 → 1 + u ^ 2 ≠ 0 → I.fnDefined .arcsinh u) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev,
    -neg_mul] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨hd, he, he0, hc, hn⟩ := hcs
  obtain ⟨hrd, hd0⟩ := R.pos _ hd
  have hD := R.root_ne hrd hd0
  have hE := R.root_ne he he0
  have hsd := R.sq _ hrd
  have hse := R.sq _ he
  generalize hDD : I.root d 2 = D at *
  generalize hEE : I.root e 2 = E' at *
  have hw : ∀ v, d * (1 + (E' * v * D⁻¹) ^ 2) = d + e * v ^ 2 := fun v => by
    rw [← hsd]
    field_simp
    linear_combination v ^ 2 * hse
  have key : ∀ v, I.rootDefined (d + e * v ^ 2) 2 → I.root (d + e * v ^ 2) 2 ≠ 0 →
      I.fnDefined .arcsinh (E' * v * D⁻¹) ∧ 1 + (E' * v * D⁻¹) ^ 2 ≠ 0 ∧
        I.root (d + e * v ^ 2) 2 = D * I.root (1 + (E' * v * D⁻¹) ^ 2) 2 := fun v h h' => by
    rw [← hw v] at h h' ⊢
    obtain ⟨h2, h3⟩ := R.mul _ _ hd h
    rw [hDD] at h3
    have h4 : 1 + (E' * v * D⁻¹) ^ 2 ≠ 0 := fun h0 => h' (by
      have := R.sq _ h
      rw [h0, mul_zero] at this ⊢
      exact pow_eq_zero_iff two_ne_zero |>.1 this)
    exact ⟨h1 _ h2 h4, h4, h3⟩
  refine ⟨hF.mono fun v h => ⟨⟨⟨he, hrd, .inl hD⟩, (key v h.2.1 (ne_zero_of_or K h.2.2)).1⟩,
    .inl (K.ne_zero _ _ h.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨⟨he, hrd, .inl hD⟩,
      (key v h.2.1 (ne_zero_of_or K h.2.2)).1⟩, h.1⟩, he, .inl hE⟩, ?_⟩⟩
  have h := hF.self_of_nhds
  have ht := K.ne_zero _ _ h.1.1
  obtain ⟨h2, h3, h4⟩ := key t h.2.1 (ne_zero_of_or K h.2.2)
  have hu : HasDerivAt (fun v => E' * v * D⁻¹) (E' * D⁻¹) t :=
    (((hasDerivAt_id' t).const_mul E').mul_const D⁻¹).congr_deriv (by ring)
  refine hasDerivAt_form (deriv_mul_parts (A := E'⁻¹) (B := -(b * n * E'⁻¹)) (W := t⁻¹)
    ((Q.arcsinh _ h2).comp t hu) (deriv_add_ln_pow K L a b h.1.1 h.1.2) hΦ (by ring))
    (fun v => by simp only [Function.comp]; ring) ?_
  rw [h4]
  field_simp

/-- RUBI 3.1.3 #12, where the logarithm of the integrand is differentiable. -/
theorem rule16_holdsF (K : PowerCalc I P) (L : LogCalc I) (Q : InvCalc I) (R : EllipticRoot I P)
    (h1 : ∀ u, I.rootDefined (1 - u ^ 2) 2 → 1 - u ^ 2 ≠ 0 → I.fnDefined .arcsin u) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev,
    -neg_mul] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨hd, he, he0, hc, hn⟩ := hcs
  obtain ⟨hrd, hd0⟩ := R.pos _ hd
  have hD := R.root_ne hrd hd0
  have hE := R.root_ne he (by simpa using he0)
  have hsd := R.sq _ hrd
  have hse := R.sq _ he
  generalize hDD : I.root d 2 = D at *
  generalize hEE : I.root (-1 * e) 2 = E' at *
  have hw : ∀ v, d * (1 - (E' * v * D⁻¹) ^ 2) = d + e * v ^ 2 := fun v => by
    rw [← hsd]
    field_simp
    linear_combination -v ^ 2 * hse
  have key : ∀ v, I.rootDefined (d + e * v ^ 2) 2 → I.root (d + e * v ^ 2) 2 ≠ 0 →
      I.fnDefined .arcsin (E' * v * D⁻¹) ∧ 1 - (E' * v * D⁻¹) ^ 2 ≠ 0 ∧
        I.root (d + e * v ^ 2) 2 = D * I.root (1 - (E' * v * D⁻¹) ^ 2) 2 := fun v h h' => by
    rw [← hw v] at h h' ⊢
    obtain ⟨h2, h3⟩ := R.mul _ _ hd h
    rw [hDD] at h3
    have h4 : 1 - (E' * v * D⁻¹) ^ 2 ≠ 0 := fun h0 => h' (by
      have := R.sq _ h
      rw [h0, mul_zero] at this ⊢
      exact pow_eq_zero_iff two_ne_zero |>.1 this)
    exact ⟨h1 _ h2 h4, h4, h3⟩
  refine ⟨hF.mono fun v h => ⟨⟨⟨he, hrd, .inl hD⟩, (key v h.2.1 (ne_zero_of_or K h.2.2)).1⟩,
    .inl (K.ne_zero _ _ h.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨⟨he, hrd, .inl hD⟩,
      (key v h.2.1 (ne_zero_of_or K h.2.2)).1⟩, h.1⟩, he, .inl hE⟩, ?_⟩⟩
  have h := hF.self_of_nhds
  have ht := K.ne_zero _ _ h.1.1
  obtain ⟨h2, h3, h4⟩ := key t h.2.1 (ne_zero_of_or K h.2.2)
  have hu : HasDerivAt (fun v => E' * v * D⁻¹) (E' * D⁻¹) t :=
    (((hasDerivAt_id' t).const_mul E').mul_const D⁻¹).congr_deriv (by ring)
  refine hasDerivAt_form (deriv_mul_parts (A := E'⁻¹) (B := -(b * n * E'⁻¹)) (W := t⁻¹)
    ((Q.arcsin _ h2 h3).comp t hu) (deriv_add_ln_pow K L a b h.1.1 h.1.2) hΦ (by ring))
    (fun v => by simp only [Function.comp]; ring) ?_
  rw [h4]
  field_simp

theorem rule15_v2fractional_real : rule15.HoldsFX rule15.heads .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_holdsF (PowerCalc.realWith E) (LogCalc.realWith E)
    (InvCalc.realWith E) (EllipticRoot.real E) fun u h h0 => by
      exact trivial⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule15_v2fractional_complex : rule15.HoldsFX rule15.heads .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule15.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule15_holdsF (Laws.offLog E).pow (LogCalc.offLog E) (invCalc_offLog E) (EllipticRoot.offLog E)
      fun u h h0 => by
        have := (rootOK_complex (E := E)).1 ⟨h, h0⟩
        change _ ∈ Complex.slitPlane
        rwa [add_comm]

theorem rule16_v2fractional_real : rule16.HoldsFX rule16.heads .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ => rule16_holdsF (PowerCalc.realWith E) (LogCalc.realWith E)
    (InvCalc.realWith E) (EllipticRoot.real E) fun u h h0 => by
      have h2 : |u| ≤ 1 := by simpa using h.2
      exact abs_le.1 h2⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule16_v2fractional_complex : rule16.HoldsFX rule16.heads .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule16.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule16_holdsF (Laws.offLog E).pow (LogCalc.offLog E) (invCalc_offLog E) (EllipticRoot.offLog E)
      fun u h h0 => by
        have := (rootOK_complex (E := E)).1 ⟨h, h0⟩
        change _ ∈ Complex.slitPlane
        exact this

end OSR.Rubi.S3_1_3
