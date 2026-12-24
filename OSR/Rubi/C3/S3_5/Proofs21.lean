module

public import OSR.Heads.Polynomial
public import OSR.Rubi.C3.S3_5.Proofs19
public import OSR.Rubi.C3.S3_5.Stated5
public import OSR.Rubi.C3.S3_5.Stated6
public import OSR.Toolkit.BranchCutDirect
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionDerivative

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: integration by parts with `ln (c (P/Q)^p)` -/

namespace OSR.Rubi.S3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- A quotient of polynomials is differentiable where the denominator is not zero. -/
theorem differentiable_ratio {f g : 𝕜 → 𝕜} {p q : Polynomial 𝕜} {t : 𝕜} (hp : ∀ v, f v = p.eval v)
    (hq : ∀ v, g v = q.eval v) (h0 : g t ≠ 0) : DifferentiableAt 𝕜 (fun v => f v * (g v)⁻¹) t := by
  obtain rfl : f = fun v => p.eval v := funext hp
  obtain rfl : g = fun v => q.eval v := funext hq
  exact (Polynomial.differentiableAt p).fun_mul ((Polynomial.differentiableAt q).fun_inv h0)

/-- The derivative of `ln (c u ^ p)`. -/
theorem deriv_ln_const_mul_pow (K : PowerCalc I P) (L : LogCalc I) {u : 𝕜 → 𝕜} {c p u' t : 𝕜} (hu : HasDerivAt u u' t)
    (h0 : u t ≠ 0) (hp : P.powDefined (u t) p) (hl : I.lnDefined (c * P.pow (u t) p)) :
    HasDerivAt (fun v => I.ln (c * P.pow (u v) p)) (p * (u' * (u t)⁻¹)) t :=
  deriv_ln_of_logDeriv L (logDeriv_const_mul c (logDeriv_pow K
    (hu.congr_deriv (by rw [mul_comm u', mul_inv_cancel_left₀ h0])) hp)) hl

/-- Integration by parts with the factor `(a + b ln (c u ^ p)) ^ n`. -/
theorem deriv_parts_ln_power (K : PowerCalc I P) (L : LogCalc I) {A u Φ : 𝕜 → 𝕜} {A' a b c n p t : 𝕜}
    (hA : HasDerivAt A A' t) (hu : DifferentiableAt 𝕜 u t) (hp : P.powDefined (u t) p)
    (hl : I.lnDefined (c * P.pow (u t) p)) (hn : P.powDefined (a + b * I.ln (c * P.pow (u t) p)) n)
    (hΦ : HasDerivAt Φ (A t * P.pow (a + b * I.ln (c * P.pow (u t) p)) (n + -1) * deriv u t * (u t)⁻¹) t) :
    HasDerivAt (fun v => A v * P.pow (a + b * I.ln (c * P.pow (u v) p)) n + -(b * n * p * Φ v))
      (A' * P.pow (a + b * I.ln (c * P.pow (u t) p)) n) t := by
  have u0 := K.ne_zero _ _ hp
  have l0 := K.ne_zero _ _ hn
  have Dp := deriv_pow_comp K (((deriv_ln_const_mul_pow K L hu.hasDerivAt u0 hp hl).const_mul b).const_add a) hn
  have h1 : P.pow (a + b * I.ln (c * P.pow (u t) p)) (n + -1) =
      P.pow (a + b * I.ln (c * P.pow (u t) p)) n * (a + b * I.ln (c * P.pow (u t) p))⁻¹ := by
    rw [← sub_eq_add_neg, K.pow_sub_one _ l0, div_eq_mul_inv]
  refine ((hA.fun_mul Dp).fun_add (hΦ.const_mul (b * n * p)).fun_neg).congr_deriv ?_
  rw [h1]
  field_simp
  ring

/-- RUBI 3.5 #4, for both domains. -/
theorem rule6_holdsF [CharZero 𝕜] (K : PowerCalc I P) (L : LogCalc I) (rd : ReadsDerivative I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, recEnv, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩⟩ := hcs
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1, w.1.1.1.2.1, q0 v w.1.1.1.2.2⟩,
      differentiable_ratio (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.1.1.1.1, w.1.1.1.2.1, q0 t w.1.1.1.2.2⟩
  have u0 := K.ne_zero _ _ w.1.1.2
  have Dl := deriv_ln_const_mul_pow K L key.self_of_nhds.2.2.hasDerivAt u0 w.1.1.2 w.1.2
  have shift : ∀ v, P.powDefined v n → P.powDefined v (n + -1) := fun v h => by
    simpa using K.shift_defined _ _ (-1) h
  refine ⟨by
      filter_upwards [hF, key] with v w z
      have h2 := shift _ w.2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, key] with v w z
      tauto, ?_⟩⟩
  have h9 := deriv_parts_ln_power (u := fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) K L (hasDerivAt_id' t) key.self_of_nhds.2.2 w.1.1.2 w.1.2 w.2 hΦ
  exact h9.congr_deriv (one_mul _)

/-- RUBI 3.5 #6, for both domains. -/
theorem rule8_holdsF [CharZero 𝕜] (K : PowerCalc I P) (L : LogCalc I) (rd : ReadsDerivative I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, recEnv, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨m1, ⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, e0⟩ := hcs
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.2.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.2.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.2.1.1.1.1, w.2.1.1.1.2.1, q0 v w.2.1.1.1.2.2⟩,
      differentiable_ratio (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.2.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.2.1.1.1.1, w.2.1.1.1.2.1, q0 t w.2.1.1.1.2.2⟩
  have u0 := K.ne_zero _ _ w.2.1.1.2
  have Dl := deriv_ln_const_mul_pow K L key.self_of_nhds.2.2.hasDerivAt u0 w.2.1.1.2 w.2.1.2
  have shift : ∀ v, P.powDefined v n → P.powDefined v (n + -1) := fun v h => by
    simpa using K.shift_defined _ _ (-1) h
  have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
  have shift' : ∀ v, P.powDefined (d + e * v) m → P.powDefined (d + e * v) (m + 1) := fun v h => by
    simpa using K.shift_defined _ _ 1 h
  refine ⟨by
      filter_upwards [hF, key] with v w z
      have h2 := shift _ w.2.2
      have h3 := shift' v w.1
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, key] with v w z
      have h3 := shift' v w.1
      tauto, ?_⟩⟩
  have h9 := deriv_parts_ln_power (u := fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) K L (deriv_linear_succ K w.1) key.self_of_nhds.2.2 w.2.1.1.2 w.2.1.2 w.2.2 hΦ
  refine ((h9.mul_const (e * (m + 1))⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  field_simp

/-- RUBI 3.5 #35, for both domains. -/
theorem rule9_holdsF [CharZero 𝕜] (K : PowerCalc I P) (L : LogCalc I) (rd : ReadsDerivative I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f) :
    AntiderivSharedHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, recEnv, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩⟩ := hcs
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1, w.1.1.1.2.1, q0 v w.1.1.1.2.2⟩,
      differentiable_ratio (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.1.1.1.1, w.1.1.1.2.1, q0 t w.1.1.1.2.2⟩
  have u0 := K.ne_zero _ _ w.1.1.2
  have Dl := deriv_ln_const_mul_pow K L key.self_of_nhds.2.2.hasDerivAt u0 w.1.1.2 w.1.2
  refine fun Φ h1 h2 => ⟨⟨hF.mono fun v w => w.2, ?_⟩, hF.mono fun v w => w.1, ?_⟩
  · filter_upwards [hF, key] with v w z
    tauto
  refine ((h1.fun_mul Dl).fun_add (h2.const_mul n).fun_neg).congr_deriv ?_
  ring

/-- RUBI 3.5 #36, for both domains. -/
theorem rule10_holdsF [CharZero 𝕜] (K : PowerCalc I P) (L : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  intro env _ t hF
  simp [rule10, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hF ⊢
  generalize env "c" = c, env "n" = n, env "Px0" = Px0, env "Px1" = Px1, env "Px2" = Px2, env "Qx0" = Qx0, env "Qx1" = Qx1, env "Qx2" = Qx2 at *
  have w := hF.self_of_nhds
  have u0 : ∀ v, P.powDefined (Px0 + Px1 * v + Px2 * v ^ 2) n → Px0 + Px1 * v + Px2 * v ^ 2 ≠ 0 := fun v h => K.ne_zero _ _ h
  have D : HasDerivAt (fun v => Px0 + Px1 * v + Px2 * v ^ 2) (Px1 + Px2 * (2 * t)) t :=
    ((((hasDerivAt_id' t).const_mul Px1).const_add Px0).fun_add ((hasDerivAt_pow 2 t).const_mul Px2)).congr_deriv
      (by push_cast; ring)
  have Dl := deriv_ln_const_mul_pow K L D (u0 t w.1.1) w.1.1 w.1.2
  refine fun Φ h1 h2 => ⟨⟨hF.mono fun v w => w.2, ?_⟩, hF.mono fun v w => w.1, ?_⟩
  · exact hF.mono fun v w => .inl (u0 v w.1.1)
  refine ((h1.fun_mul Dl).fun_add (h2.const_mul n).fun_neg).congr_deriv ?_
  ring
end

/-- RUBI 3.5 #4, over ℝ. -/
theorem rule6_v2fractional_real : rule6.HoldsFX rule6.heads .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.derivative], fun E hE =>
    rule6_holdsF (PowerCalc.realWith E) (LogCalc.realWith E) (readsDerivative_real (by simp [rule6.heads]) hE)
      (fun f => hE Heads.polyQ (by simp [rule6.heads]) _ rfl [f] [])⟩

/-- RUBI 3.5 #4, off the branch cut. -/
theorem rule6_nonconstant_v2fractional_complex : rule6_nonconstant.HoldsFX rule6_nonconstant.heads .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule6_nonconstant.heads, Heads.polyQ, Heads.derivative,
      Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      have dn := readsNonconstant_complex (by simp [rule6_nonconstant.heads]) hE
      have hpoly : ∀ f, (Interp.complex.withExt E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f :=
        (fun f => hE Heads.polyQ (by simp [rule6_nonconstant.heads]) _ rfl [f] [])
      simp [rule6_nonconstant, rule6, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, K.pow_neg_one, dn _, hpoly, -eventually_and] at hcs hF ⊢
      obtain ⟨⟨-, pp, hp⟩, ⟨-, pq, hq⟩, p0, -, nu⟩ := hcs
      have hF' := hF.mono fun v w => w.1
      have q0 := hF'.mono fun v w => w.1.1.2.2.elim id (K.ne_zero _ _)
      have u0 := hF'.mono fun v w => K.ne_zero _ _ w.1.2
      have Du := q0.mono fun v h => differentiable_ratio (fun v => (hp v).2) (fun v => (hq v).2) h
      have Nu := Filter.not_eventually.2 (nu t (hF'.mono fun v w => have q := w.1.1.2.2.elim id (K.ne_zero _ _)
        ⟨⟨w.1.1.1, w.1.1.2.1, q⟩, left_ne_zero_of_mul (K.ne_zero _ _ w.1.2), q⟩))
      refine ⟨hF'.mono fun v w => w.1, ?_⟩
      exact (moves_pow p0 Du (Varies.of_nonconstant Du Nu) (hF'.mono fun v w => .inr w.1.2)).2.const_mul
        (left_ne_zero_of_mul (show _ * _ ≠ 0 from hF'.self_of_nhds.2)))
    fun E hE => antiderivRecHoldsF_append (rule6_holdsF (Laws.offLog E).pow (Toolkit.LogCalc.offLog E)
      (readsDerivative_complex (by simp [rule6_nonconstant.heads]) hE).offLog (fun f => hE Heads.polyQ (by simp [rule6_nonconstant.heads]) _ rfl [f] []))

/-- RUBI 3.5 #5, with `ln |·|` over ℝ. -/
theorem rule7_real_form_v2fractional_real : rule7_real_form.HoldsFX rule7_real_form.heads .real :=
  ⟨by simp [Supported, rule7_real_form.heads, Heads.polyQ, Heads.derivative], fun E hE env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    have rd := readsDerivative_real (by simp [rule7_real_form.heads]) hE
    have hpoly : ∀ f, (Interp.real.withExt E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f :=
      (fun f => hE Heads.polyQ (by simp [rule7_real_form.heads]) _ rfl [f] [])
    simp [rule7_real_form, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, recEnv, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
    obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, e0⟩ := hcs
    have q0 : ∀ v, (¬(Interp.real.withExt E).ext.fn "Q" [v] = 0 ∨ (PowerExt.realWith E).powDefined ((Interp.real.withExt E).ext.fn "Q" [v]) (-1)) → ¬(Interp.real.withExt E).ext.fn "Q" [v] = 0 :=
      fun v h => h.elim id (K.ne_zero _ _)
    have key : ∀ᶠ v in 𝓝 t, (¬(Interp.real.withExt E).ext.fn "P" [v] = 0 ∧ ¬(Interp.real.withExt E).ext.fn "Q" [v] = 0) ∧
        (∀ᶠ v in 𝓝 v, (Interp.real.withExt E).ext.fnDefined "P" [v] ∧ (Interp.real.withExt E).ext.fnDefined "Q" [v] ∧ ¬(Interp.real.withExt E).ext.fn "Q" [v] = 0) ∧
          DifferentiableAt ℝ (fun v => ((Interp.real.withExt E).ext.fn "P" [v] * ((Interp.real.withExt E).ext.fn "Q" [v])⁻¹)) v := by
      filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
      have h := K.ne_zero _ _ w.1.1.1.2
      exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1.1, w.1.1.1.1.2.1, q0 v w.1.1.1.1.2.2⟩,
        differentiable_ratio (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.1.2.2)⟩
    have w := hF.self_of_nhds
    have hex : ∃ v, (Interp.real.withExt E).ext.fnDefined "P" [v] ∧ (Interp.real.withExt E).ext.fnDefined "Q" [v] ∧ ¬(Interp.real.withExt E).ext.fn "Q" [v] = 0 :=
      ⟨t, w.1.1.1.1.1, w.1.1.1.1.2.1, q0 t w.1.1.1.1.2.2⟩
    have u0 := K.ne_zero _ _ w.1.1.1.2
    have Dl := deriv_ln_const_mul_pow K L key.self_of_nhds.2.2.hasDerivAt u0 w.1.1.1.2 w.1.1.2
    have shift : ∀ v, (PowerExt.realWith E).powDefined v n → (PowerExt.realWith E).powDefined v (n + -1) := fun v h => by
      simpa using K.shift_defined _ _ (-1) h
    have y0 : ∀ v, (¬d + e * v = 0 ∨ (PowerExt.realWith E).powDefined (d + e * v) (-1)) → d + e * v ≠ 0 := fun v h => h.elim id (K.ne_zero _ _)
    refine ⟨by
        filter_upwards [hF, key] with v w z
        have h2 := shift _ w.1.2
        have h3 := y0 v w.2
        exact ⟨⟨⟨h3, w.1.1, h2⟩, hex, z.2⟩, w.1.1.1.1, .inl z.1⟩, fun Φ hΦ => ⟨by
        filter_upwards [hF, key] with v w z
        have h3 := y0 v w.2
        exact ⟨⟨h3, w.1⟩, .inl e0⟩, ?_⟩⟩
    have h9 := deriv_parts_ln_power (u := fun v => ((Interp.real.withExt E).ext.fn "P" [v] * ((Interp.real.withExt E).ext.fn "Q" [v])⁻¹)) K L (chain (f := fun v => d + e * v) (Real.hasDerivAt_log (y0 t w.2)) (((hasDerivAt_id' t).const_mul e).const_add d)) key.self_of_nhds.2.2 w.1.1.1.2 w.1.1.2 w.1.2 hΦ
    refine ((h9.mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
    field_simp⟩

/-- RUBI 3.5 #5, off the branch cuts. -/
theorem rule7_nonconstant_v2fractional_complex : rule7_nonconstant.HoldsFX rule7_nonconstant.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule7_nonconstant.heads, Heads.polyQ, Heads.derivative,
      Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => cutThin_add (by decide) fun env hcs t hF => by
      have K := PowerCalc.complexWith E
      have dn := readsNonconstant_complex (by simp [rule7_nonconstant.heads]) hE
      have hpoly : ∀ f, (Interp.complex.withExt E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f :=
        (fun f => hE Heads.polyQ (by simp [rule7_nonconstant.heads]) _ rfl [f] [])
      simp [rule7_nonconstant, rule7, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, K.pow_neg_one, dn _, hpoly, -eventually_and] at hcs hF ⊢
      obtain ⟨⟨-, pp, hp⟩, ⟨-, pq, hq⟩, -, p0, -, nu⟩ := hcs
      have hF' := hF.mono fun v w => w.1.1
      have q0 := hF'.mono fun v w => w.1.1.2.2.elim id (K.ne_zero _ _)
      have u0 := hF'.mono fun v w => K.ne_zero _ _ w.1.2
      have Du := q0.mono fun v h => differentiable_ratio (fun v => (hp v).2) (fun v => (hq v).2) h
      have Nu := Filter.not_eventually.2 (nu t (hF'.mono fun v w => have q := w.1.1.2.2.elim id (K.ne_zero _ _)
        ⟨⟨w.1.1.1, w.1.1.2.1, q⟩, left_ne_zero_of_mul (K.ne_zero _ _ w.1.2), q⟩))
      refine ⟨hF'.mono fun v w => w.1, ?_⟩
      exact (moves_pow p0 Du (Varies.of_nonconstant Du Nu) (hF'.mono fun v w => .inr w.1.2)).2.const_mul
        (left_ne_zero_of_mul (show _ * _ ≠ 0 from hF'.self_of_nhds.2))) fun E hE env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    have rd := (readsDerivative_complex (by simp [rule7_nonconstant.heads]) hE).offLog
    have hpoly : ∀ f, (offLog E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f :=
      (fun f => hE Heads.polyQ (by simp [rule7_nonconstant.heads]) _ rfl [f] [])
    replace hcs := fun c hc => hcs c (List.mem_append_left _ hc)
    simp [rule7_nonconstant, rule7, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, recEnv, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
    obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, e0⟩ := hcs
    have q0 : ∀ v, (¬(offLog E).ext.fn "Q" [v] = 0 ∨ (offLogPower E).powDefined ((offLog E).ext.fn "Q" [v]) (-1)) → ¬(offLog E).ext.fn "Q" [v] = 0 :=
      fun v h => h.elim id (K.ne_zero _ _)
    have key : ∀ᶠ v in 𝓝 t, (¬(offLog E).ext.fn "P" [v] = 0 ∧ ¬(offLog E).ext.fn "Q" [v] = 0) ∧
        (∀ᶠ v in 𝓝 v, (offLog E).ext.fnDefined "P" [v] ∧ (offLog E).ext.fnDefined "Q" [v] ∧ ¬(offLog E).ext.fn "Q" [v] = 0) ∧
          DifferentiableAt ℂ (fun v => ((offLog E).ext.fn "P" [v] * ((offLog E).ext.fn "Q" [v])⁻¹)) v := by
      filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
      have h := K.ne_zero _ _ w.1.1.1.2
      exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1.1, w.1.1.1.1.2.1, q0 v w.1.1.1.1.2.2⟩,
        differentiable_ratio (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.1.2.2)⟩
    have w := hF.self_of_nhds
    have hex : ∃ v, (offLog E).ext.fnDefined "P" [v] ∧ (offLog E).ext.fnDefined "Q" [v] ∧ ¬(offLog E).ext.fn "Q" [v] = 0 :=
      ⟨t, w.1.1.1.1.1, w.1.1.1.1.2.1, q0 t w.1.1.1.1.2.2⟩
    have u0 := K.ne_zero _ _ w.1.1.1.2
    have Dl := deriv_ln_const_mul_pow K L key.self_of_nhds.2.2.hasDerivAt u0 w.1.1.1.2 w.1.1.2
    have shift : ∀ v, (offLogPower E).powDefined v n → (offLogPower E).powDefined v (n + -1) := fun v h => by
      simpa using K.shift_defined _ _ (-1) h
    have y0 : ∀ v, (¬d + e * v = 0 ∨ (offLogPower E).powDefined (d + e * v) (-1)) → d + e * v ≠ 0 := fun v h => h.elim id (K.ne_zero _ _)
    refine ⟨by
        filter_upwards [hF, key, hD] with v w z z'
        have h2 := shift _ w.1.2
        have h3 := y0 v w.2
        exact ⟨⟨⟨z'.2, w.1.1, h2⟩, hex, z.2⟩, w.1.1.1.1, .inl z.1⟩, fun Φ hΦ => ⟨by
        filter_upwards [hF, key, hD] with v w z z'
        have h3 := y0 v w.2
        exact ⟨⟨z'.2, w.1⟩, .inl e0⟩, ?_⟩⟩
    have h9 := deriv_parts_ln_power (u := fun v => ((offLog E).ext.fn "P" [v] * ((offLog E).ext.fn "Q" [v])⁻¹)) K L (chain (f := fun v => d + e * v) (L.ln _ hD.self_of_nhds.2) (((hasDerivAt_id' t).const_mul e).const_add d)) key.self_of_nhds.2.2 w.1.1.1.2 w.1.1.2 w.1.2 hΦ
    refine ((h9.mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
    field_simp

/-- RUBI 3.5 #6, over ℝ. -/
theorem rule8_v2fractional_real : rule8.HoldsFX rule8.heads .real :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ, Heads.derivative], fun E hE =>
    rule8_holdsF (PowerCalc.realWith E) (LogCalc.realWith E) (readsDerivative_real (by simp [rule8.heads]) hE)
      (fun f => hE Heads.polyQ (by simp [rule8.heads]) _ rfl [f] [])⟩

/-- RUBI 3.5 #6, off the branch cut. -/
theorem rule8_nonconstant_v2fractional_complex : rule8_nonconstant.HoldsFX rule8_nonconstant.heads .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule8_nonconstant.heads, Heads.polyQ, Heads.derivative,
      Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      have dn := readsNonconstant_complex (by simp [rule8_nonconstant.heads]) hE
      have hpoly : ∀ f, (Interp.complex.withExt E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f :=
        (fun f => hE Heads.polyQ (by simp [rule8_nonconstant.heads]) _ rfl [f] [])
      simp [rule8_nonconstant, rule8, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, K.pow_neg_one, dn _, hpoly, -eventually_and] at hcs hF ⊢
      obtain ⟨-, ⟨-, pp, hp⟩, ⟨-, pq, hq⟩, -, p0, -, nu⟩ := hcs
      have hF' := hF.mono fun v w => w.2.1
      have q0 := hF'.mono fun v w => w.1.1.2.2.elim id (K.ne_zero _ _)
      have u0 := hF'.mono fun v w => K.ne_zero _ _ w.1.2
      have Du := q0.mono fun v h => differentiable_ratio (fun v => (hp v).2) (fun v => (hq v).2) h
      have Nu := Filter.not_eventually.2 (nu t (hF'.mono fun v w => have q := w.1.1.2.2.elim id (K.ne_zero _ _)
        ⟨⟨w.1.1.1, w.1.1.2.1, q⟩, left_ne_zero_of_mul (K.ne_zero _ _ w.1.2), q⟩))
      refine ⟨hF'.mono fun v w => w.1, ?_⟩
      exact (moves_pow p0 Du (Varies.of_nonconstant Du Nu) (hF'.mono fun v w => .inr w.1.2)).2.const_mul
        (left_ne_zero_of_mul (show _ * _ ≠ 0 from hF'.self_of_nhds.2)))
    fun E hE => antiderivRecHoldsF_append (rule8_holdsF (Laws.offLog E).pow (Toolkit.LogCalc.offLog E)
      (readsDerivative_complex (by simp [rule8_nonconstant.heads]) hE).offLog (fun f => hE Heads.polyQ (by simp [rule8_nonconstant.heads]) _ rfl [f] []))

/-- RUBI 3.5 #35, over ℝ. -/
theorem rule9_v2fractional_real : rule9.HoldsFX rule9.heads .real :=
  ⟨by simp [Supported, rule9.heads, Heads.polyQ, Heads.derivative], fun E hE =>
    rule9_holdsF (PowerCalc.realWith E) (LogCalc.realWith E) (readsDerivative_real (by simp [rule9.heads]) hE)
      (fun f => hE Heads.polyQ (by simp [rule9.heads]) _ rfl [f] [])⟩

/-- RUBI 3.5 #35, off the branch cut. -/
theorem rule9_nonconstant_v2fractional_complex : rule9_nonconstant.HoldsFX rule9_nonconstant.heads .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule9_nonconstant.heads, Heads.polyQ, Heads.derivative,
      Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      have dn := readsNonconstant_complex (by simp [rule9_nonconstant.heads]) hE
      have hpoly : ∀ f, (Interp.complex.withExt E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f :=
        (fun f => hE Heads.polyQ (by simp [rule9_nonconstant.heads]) _ rfl [f] [])
      simp [rule9_nonconstant, rule9, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, K.pow_neg_one, dn _, hpoly, -eventually_and] at hcs hF ⊢
      obtain ⟨⟨-, pp, hp⟩, ⟨-, pq, hq⟩, p0, -, nu⟩ := hcs
      have hF' := hF.mono fun v w => w.1
      have q0 := hF'.mono fun v w => w.1.1.2.2.elim id (K.ne_zero _ _)
      have u0 := hF'.mono fun v w => K.ne_zero _ _ w.1.2
      have Du := q0.mono fun v h => differentiable_ratio (fun v => (hp v).2) (fun v => (hq v).2) h
      have Nu := Filter.not_eventually.2 (nu t (hF'.mono fun v w => have q := w.1.1.2.2.elim id (K.ne_zero _ _)
        ⟨⟨w.1.1.1, w.1.1.2.1, q⟩, left_ne_zero_of_mul (K.ne_zero _ _ w.1.2), q⟩))
      refine ⟨hF'.mono fun v w => w.1, ?_⟩
      exact (moves_pow p0 Du (Varies.of_nonconstant Du Nu) (hF'.mono fun v w => .inr w.1.2)).2.const_mul
        (left_ne_zero_of_mul (show _ * _ ≠ 0 from hF'.self_of_nhds.2)))
    fun E hE => antiderivSharedHoldsF_conditions (rule9_holdsF (Laws.offLog E).pow (Toolkit.LogCalc.offLog E)
      (readsDerivative_complex (by simp [rule9_nonconstant.heads]) hE).offLog (fun f => hE Heads.polyQ (by simp [rule9_nonconstant.heads]) _ rfl [f] []))
      fun _ hc _ _ c hm => hc c (List.mem_append_left _ hm)

/-- RUBI 3.5 #36, over ℝ. -/
theorem rule10_v2fractional_real : rule10.HoldsFX rule10.heads .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (PowerCalc.realWith E) (LogCalc.realWith E)⟩

/-- RUBI 3.5 #36, off the branch cut. -/
theorem rule10_nonconstant_v2fractional_complex : rule10_nonconstant.HoldsFX rule10_nonconstant.heads .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule10_nonconstant.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule10_nonconstant, rule10, CondF, DefinedF, evalF, K.pow_two, -eventually_and] at hcs hF ⊢
      generalize env "Px0" = a, env "Px1" = b, env "Px2" = c, env "n" = n, env "c" = k at *
      have hd : ∀ v : ℂ, HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * v) v := fun v =>
        ((((hasDerivAt_id' v).const_mul b).const_add a).fun_add ((hasDerivAt_pow 2 v).const_mul c)).congr_deriv
          (by push_cast; ring)
      have hv : Varies t fun v => a + b * v + c * v ^ 2 := ⟨fun v => b + 2 * c * v,
        (linear_ne_zero (b := 2 * c) (hcs.2.imp id fun h => mul_ne_zero two_ne_zero h)).mono fun v h => ⟨hd v, h⟩⟩
      refine ⟨hF.mono fun v w => w.1.1, ?_⟩
      exact (moves_pow hcs.1 (.of_forall fun v => (hd v).differentiableAt) hv (hF.mono fun v w => .inr w.1.1)).2.const_mul
        (left_ne_zero_of_mul (show _ * _ ≠ 0 from hF.self_of_nhds.1.2)))
    fun E _ => antiderivSharedHoldsF_conditions (rule10_holdsF (Laws.offLog E).pow (Toolkit.LogCalc.offLog E))
      fun env _ t _ c hc => by simp [rule10] at hc

end OSR.Rubi.S3_5
