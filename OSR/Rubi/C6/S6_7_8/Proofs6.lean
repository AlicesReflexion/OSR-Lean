module

public import OSR.Rubi.C6.S6_7_8.Stated
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: powers of hyperbolic functions of `d (a + b ln x)`

With `X = e^(d (a + b ln x))` and `w = 1 ∓ X⁻²`, `sinh = X w / 2` and `csch = 2 / (X w)` (`cosh` and `sech` with
the other sign).  So `sinh^p / (x^(b d p) w^p)` has the derivative `0`, and it is taken out of the integral.
Over ℂ the branch cuts of `x^(b d p)` and `w^p` are left out. -/

namespace OSR.Rubi.S6_7_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

variable (I P) in
/-- `ln` is differentiable at `v`, and every power of `v` has its value `e^(q ln v)`. -/
def HasPowers (v : 𝕜) : Prop :=
  (v ≠ 0 ∧ HasDerivAt I.ln v⁻¹ v) ∧ ∀ q, P.powDefined v q ∧ P.pow v q = I.exp (q * I.ln v)

theorem HasPowers.real {E : Ext ℝ} {v : ℝ} (h : 0 < v) :
    HasPowers (Interp.real.withExt E) (PowerExt.realWith E) v :=
  ⟨⟨h.ne', Real.hasDerivAt_log h.ne'⟩, fun q => ⟨.inl h, (Real.rpow_def_of_pos h q).trans (by rw [mul_comm]; rfl)⟩⟩

theorem HasPowers.complex {E : Ext ℂ} {v : ℂ} (h : v ∈ Complex.slitPlane) :
    HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v :=
  ⟨⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩, fun q => ⟨.inl h,
    (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h) q).trans (by rw [mul_comm]; rfl)⟩⟩

/-- `S^p / (w^p e^(q p l))` is constant where `S' / S = w' / w + q / t`. -/
theorem factor_deriv (K : PowerCalc I P) (fc : FunCalc I) {S w l : 𝕜 → 𝕜} {S' w' t p q : 𝕜} (ht : t ≠ 0)
    (hS : HasDerivAt S S' t) (hw : HasDerivAt w w' t) (hl : HasDerivAt l t⁻¹ t) (h1 : P.powDefined (S t) p)
    (h2 : P.powDefined (w t) p) (h3 : P.pow (w t) p ≠ 0)
    (h : S' * w t = S t * (q * t⁻¹ * w t + w')) :
    HasDerivAt (fun v => P.pow (S v) p * ((P.pow (w v) p)⁻¹ * (I.exp (q * p * l v))⁻¹)) 0 t := by
  have hS0 := K.ne_zero _ _ h1
  have hw0 := K.ne_zero _ _ h2
  have hE := fc.exp_ne (q * p * l t)
  have h' : S' = S t * (q * t⁻¹ * w t + w') / w t := by rw [← h, mul_div_cancel_right₀ _ hw0]
  subst h'
  refine ((K.hasDerivAt_comp' h1 hS).fun_mul (((K.hasDerivAt_comp' h2 hw).fun_inv h3).fun_mul
    (((fc.exp _).comp t (hl.const_mul (q * p))).fun_inv hE))).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- `S^p w^p / e^(-q p l)` is constant where `S' / S = -(w' / w + q / t)`. -/
theorem factor_deriv' (K : PowerCalc I P) (fc : FunCalc I) {S w l : 𝕜 → 𝕜} {S' w' t p q : 𝕜} (ht : t ≠ 0)
    (hS : HasDerivAt S S' t) (hw : HasDerivAt w w' t) (hl : HasDerivAt l t⁻¹ t) (h1 : P.powDefined (S t) p)
    (h2 : P.powDefined (w t) p) (h : S' * w t = -(S t * (q * t⁻¹ * w t + w'))) :
    HasDerivAt (fun v => P.pow (S v) p * P.pow (w v) p * (I.exp (-(q * p) * l v))⁻¹) 0 t := by
  have hS0 := K.ne_zero _ _ h1
  have hw0 := K.ne_zero _ _ h2
  have hE := fc.exp_ne (-(q * p) * l t)
  have h' : S' = -(S t * (q * t⁻¹ * w t + w')) / w t := by rw [← h, mul_div_cancel_right₀ _ hw0]
  subst h'
  refine (((K.hasDerivAt_comp' h1 hS).fun_mul (K.hasDerivAt_comp' h2 hw)).fun_mul
    (((fc.exp _).comp t (hl.const_mul (-(q * p)))).fun_inv hE)).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- `w = 1 + ε X⁻²` with `X = e^(d (a + b ln v))`, and its derivative. -/
theorem base_deriv (fc : FunCalc I) (ε a b d : 𝕜) {t : 𝕜} (ht : HasDerivAt I.ln t⁻¹ t) :
    HasDerivAt (fun v => 1 + ε * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹)
      (-(2 * ε * (b * d) * t⁻¹ * (I.exp (d * (a + b * I.ln t)) ^ 2)⁻¹)) t := by
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have h := (fc.exp _).comp t (((ht.const_mul b).const_add a).const_mul d)
  refine ((((h.fun_pow 2).fun_inv (pow_ne_zero 2 hE)).const_mul ε).const_add 1).congr_deriv ?_
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

theorem exp_two (fc : FunCalc I) (u : 𝕜) : I.exp (2 * u) = I.exp u ^ 2 := by rw [two_mul, fc.exp_add, sq]

/-- The new base in terms of `X`. -/
theorem base_eq (fc : FunCalc I) {v : 𝕜} (h : HasPowers I P v) (a b d : 𝕜) :
    (P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹ = (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := by
  rw [(h.2 _).2, ← mul_inv, ← fc.exp_add, ← exp_two fc]
  congr 2
  ring

theorem base_eq' (fc : FunCalc I) {v : 𝕜} (h : HasPowers I P v) (a b d : 𝕜) :
    I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d)) = (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := by
  rw [(h.2 _).2, ← fc.exp_add, ← exp_two fc, ← fc.exp_neg]
  congr 1
  ring

/-- `w` varies with `x`. -/
theorem base_varies {E : Ext ℂ} {f : ℂ → ℂ} {ε a b d t : ℂ} (hε : ε ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (ht : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane)
    (h : ∀ v ∈ Complex.slitPlane, f v = 1 + ε * ((Interp.complex.withExt E).exp
      (d * (a + b * (Interp.complex.withExt E).ln v)) ^ 2)⁻¹) : Varies t f :=
  ⟨_, nhdsWithin_le_nhds <| (eventually_eventually_nhds.2 ht).mono fun v hv =>
    have h0 := Complex.slitPlane_ne_zero hv.self_of_nhds
    ⟨(base_deriv (FunCalc.complexWith E) ε a b d (Complex.hasDerivAt_log hv.self_of_nhds)).congr_of_eventuallyEq
      (hv.mono h), neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hε)
        (mul_ne_zero hb hd)) (inv_ne_zero h0)) (inv_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _))))⟩⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rule11_recF (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedF I P (Function.update env "x" v) F' →
      DefinedF I P (Function.update env "x" v) rule11.body ∧ evalF I P (Function.update env "x" v) F' =
        evalF I P (Function.update env "x" v) rule11.body ∧ HasPowers I P v ∧
        P.powDefined (1 + -((P.pow v (2 * env "b" * env "d"))⁻¹ * (I.exp (2 * env "a" * env "d"))⁻¹)) (env "p")) :
    AntiderivRecHoldsF I P "x" rule11.conditions F' rule11.result rule11.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rule11, DefinedF, evalF, recEnv, fc.sinh_def, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hq : ∀ᶠ v in 𝓝 t, ¬I.exp (2 * a * d) = 0 ∧ ¬P.pow v (2 * b * d) = 0 ∨
      P.powDefined (I.exp (2 * a * d) * P.pow v (2 * b * d)) (-1) :=
    hG.mono fun v h => .inl ⟨fc.exp_ne _, A.ne_zero _ _ (h.1.2 _).1⟩
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨hp _, ⟨hp _, hq⟩, hw⟩, fun Φ hΦ => ⟨⟨hF, ⟨hp _, ⟨hp _, hq⟩, hw⟩,
    hG.mono fun v h => .inl ⟨A.ne_zero _ _ (h.1.2 _).1, A.ne_zero _ _ h.2⟩⟩, ?_⟩⟩
  have hS := hF.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, HasPowers I P v → 1 + -((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹) =
      1 + (-1) * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [base_eq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hs := (fc.sinh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .sinh (d * (a + b * I.ln v))) p * ((P.pow (1 + -((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p)⁻¹ *
      (P.pow v (b * d * p))⁻¹)) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (factor_deriv K fc ht hs (base_deriv fc _ a b d hx.1.2) hx.1.2 hS
    hwt (A.ne_zero _ _ hwt) (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply, fc.sinh_exp, fc.cosh_exp]
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (b * d * p)).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + -((P.pow t (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p = W at *
  generalize P.pow t (b * d * p) = Z at *
  field_simp
  ring

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real := by
  refine ⟨by simp [Supported, rule11.heads], fun E _ => rule11_recF (.realWith E) (PowerAlg.realWith E) (.realWith E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := FunCalc.realWith E
  simp [rule11, DefinedF, evalF, fc.sinh_def] at h
  obtain ⟨h0, h2⟩ := h
  have hv : HasPowers (Interp.real.withExt E) (PowerExt.realWith E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [base_eq fc hv, ← neg_one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := defined_of_eq_mul (z := 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := Real.exp (d * (a + b * Real.log v)) * 2⁻¹) (by positivity) (by
    have := fc.sinh_exp (d * (a + b * Real.log v))
    refine this.trans ?_
    change (Real.exp _ - (Real.exp _)⁻¹) * _ = _
    field_simp
    ring)
  exact hw

theorem rule11_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule11.conditions rule11.body rule11.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule11, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, base_varies (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2, fc.exp_ne]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← base_eq fc hv]
    simp [evalF, K.pow_neg_one]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex := by
  refine ⟨by simp [Supported, rule11.heads], fun E _ => ⟨rule11_cut E, ?_⟩⟩
  refine rule11_recF (.complexWith E) (PowerAlg.complexWith E) (.complexWith E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
  have K := PowerCalc.complexWith E
  simp [evalF, K.pow_neg_one] at h2
  exact ⟨h1, evalF_cutAway _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rule12_recF (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedF I P (Function.update env "x" v) F' →
      DefinedF I P (Function.update env "x" v) rule12.body ∧ evalF I P (Function.update env "x" v) F' =
        evalF I P (Function.update env "x" v) rule12.body ∧ HasPowers I P v ∧
        P.powDefined (1 + ((P.pow v (2 * env "b" * env "d"))⁻¹ * (I.exp (2 * env "a" * env "d"))⁻¹)) (env "p")) :
    AntiderivRecHoldsF I P "x" rule12.conditions F' rule12.result rule12.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rule12, DefinedF, evalF, recEnv, fc.cosh_def, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hq : ∀ᶠ v in 𝓝 t, ¬I.exp (2 * a * d) = 0 ∧ ¬P.pow v (2 * b * d) = 0 ∨
      P.powDefined (I.exp (2 * a * d) * P.pow v (2 * b * d)) (-1) :=
    hG.mono fun v h => .inl ⟨fc.exp_ne _, A.ne_zero _ _ (h.1.2 _).1⟩
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨hp _, ⟨hp _, hq⟩, hw⟩, fun Φ hΦ => ⟨⟨hF, ⟨hp _, ⟨hp _, hq⟩, hw⟩,
    hG.mono fun v h => .inl ⟨A.ne_zero _ _ (h.1.2 _).1, A.ne_zero _ _ h.2⟩⟩, ?_⟩⟩
  have hS := hF.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, HasPowers I P v → 1 + ((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹) =
      1 + 1 * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [base_eq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hs := (fc.cosh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .cosh (d * (a + b * I.ln v))) p * ((P.pow (1 + ((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p)⁻¹ *
      (P.pow v (b * d * p))⁻¹)) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (factor_deriv K fc ht hs (base_deriv fc _ a b d hx.1.2) hx.1.2 hS
    hwt (A.ne_zero _ _ hwt) (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply, fc.sinh_exp, fc.cosh_exp]
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (b * d * p)).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + ((P.pow t (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p = W at *
  generalize P.pow t (b * d * p) = Z at *
  field_simp
  ring

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real := by
  refine ⟨by simp [Supported, rule12.heads], fun E _ => rule12_recF (.realWith E) (PowerAlg.realWith E) (.realWith E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := FunCalc.realWith E
  simp [rule12, DefinedF, evalF, fc.cosh_def] at h
  obtain ⟨h0, h2⟩ := h
  have hv : HasPowers (Interp.real.withExt E) (PowerExt.realWith E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [base_eq fc hv, ← one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := defined_of_eq_mul (z := 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := Real.exp (d * (a + b * Real.log v)) * 2⁻¹) (by positivity) (by
    have := fc.cosh_exp (d * (a + b * Real.log v))
    refine this.trans ?_
    change (Real.exp _ + (Real.exp _)⁻¹) * _ = _
    field_simp)
  exact hw

theorem rule12_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule12.conditions rule12.body rule12.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule12, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, base_varies (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2, fc.exp_ne]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← base_eq fc hv]
    simp [evalF, K.pow_neg_one]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex := by
  refine ⟨by simp [Supported, rule12.heads], fun E _ => ⟨rule12_cut E, ?_⟩⟩
  refine rule12_recF (.complexWith E) (PowerAlg.complexWith E) (.complexWith E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
  have K := PowerCalc.complexWith E
  simp [evalF, K.pow_neg_one] at h2
  exact ⟨h1, evalF_cutAway _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rule23_recF (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedF I P (Function.update env "x" v) F' →
      DefinedF I P (Function.update env "x" v) rule23.body ∧ evalF I P (Function.update env "x" v) F' =
        evalF I P (Function.update env "x" v) rule23.body ∧ HasPowers I P v ∧
        P.powDefined (1 + -((P.pow v (2 * env "b" * env "d"))⁻¹ * (I.exp (2 * env "a" * env "d"))⁻¹)) (env "p")) :
    AntiderivRecHoldsF I P "x" rule23.conditions F' rule23.result rule23.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rule23, DefinedF, evalF, recEnv, fc.sinh_def, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hq : ∀ᶠ v in 𝓝 t, ¬I.exp (2 * a * d) = 0 ∧ ¬P.pow v (2 * b * d) = 0 ∨
      P.powDefined (I.exp (2 * a * d) * P.pow v (2 * b * d)) (-1) :=
    hG.mono fun v h => .inl ⟨fc.exp_ne _, A.ne_zero _ _ (h.1.2 _).1⟩
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨⟨hF.1, hp _⟩, ⟨hp _, hq⟩, hw⟩, fun Φ hΦ => ⟨⟨hF.2, ⟨hp _, ⟨hp _, hq⟩, hw⟩,
    hG.mono fun v h => .inl ⟨A.ne_zero _ _ (h.1.2 _).1, A.ne_zero _ _ h.2⟩⟩, ?_⟩⟩
  have hS := hF.2.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, HasPowers I P v → 1 + -((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹) =
      1 + (-1) * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [base_eq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hs := (fc.sinh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .sinh (d * (a + b * I.ln v))) p * ((P.pow (1 + -((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p)⁻¹ *
      (P.pow v (b * d * p))⁻¹)) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (factor_deriv K fc ht hs (base_deriv fc _ a b d hx.1.2) hx.1.2 hS
    hwt (A.ne_zero _ _ hwt) (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply, fc.sinh_exp, fc.cosh_exp]
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (b * d * p)).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + -((P.pow t (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p = W at *
  generalize P.pow t (b * d * p) = Z at *
  field_simp
  ring

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real := by
  refine ⟨by simp [Supported, rule23.heads], fun E _ => rule23_recF (.realWith E) (PowerAlg.realWith E) (.realWith E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := FunCalc.realWith E
  simp [rule23, DefinedF, evalF, fc.sinh_def] at h
  obtain ⟨-, h0, h2⟩ := h
  have hv : HasPowers (Interp.real.withExt E) (PowerExt.realWith E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [base_eq fc hv, ← neg_one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := defined_of_eq_mul (z := 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := Real.exp (d * (a + b * Real.log v)) * 2⁻¹) (by positivity) (by
    have := fc.sinh_exp (d * (a + b * Real.log v))
    refine this.trans ?_
    change (Real.exp _ - (Real.exp _)⁻¹) * _ = _
    field_simp
    ring)
  exact hw

theorem rule23_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule23.conditions rule23.body rule23.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule23, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, base_varies (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2, fc.exp_ne]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← base_eq fc hv]
    simp [evalF, K.pow_neg_one]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex := by
  refine ⟨by simp [Supported, rule23.heads], fun E _ => ⟨rule23_cut E, ?_⟩⟩
  refine rule23_recF (.complexWith E) (PowerAlg.complexWith E) (.complexWith E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
  have K := PowerCalc.complexWith E
  simp [evalF, K.pow_neg_one] at h2
  exact ⟨h1, evalF_cutAway _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rule24_recF (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedF I P (Function.update env "x" v) F' →
      DefinedF I P (Function.update env "x" v) rule24.body ∧ evalF I P (Function.update env "x" v) F' =
        evalF I P (Function.update env "x" v) rule24.body ∧ HasPowers I P v ∧
        P.powDefined (1 + ((P.pow v (2 * env "b" * env "d"))⁻¹ * (I.exp (2 * env "a" * env "d"))⁻¹)) (env "p")) :
    AntiderivRecHoldsF I P "x" rule24.conditions F' rule24.result rule24.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rule24, DefinedF, evalF, recEnv, fc.cosh_def, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hq : ∀ᶠ v in 𝓝 t, ¬I.exp (2 * a * d) = 0 ∧ ¬P.pow v (2 * b * d) = 0 ∨
      P.powDefined (I.exp (2 * a * d) * P.pow v (2 * b * d)) (-1) :=
    hG.mono fun v h => .inl ⟨fc.exp_ne _, A.ne_zero _ _ (h.1.2 _).1⟩
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨⟨hF.1, hp _⟩, ⟨hp _, hq⟩, hw⟩, fun Φ hΦ => ⟨⟨hF.2, ⟨hp _, ⟨hp _, hq⟩, hw⟩,
    hG.mono fun v h => .inl ⟨A.ne_zero _ _ (h.1.2 _).1, A.ne_zero _ _ h.2⟩⟩, ?_⟩⟩
  have hS := hF.2.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, HasPowers I P v → 1 + ((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹) =
      1 + 1 * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [base_eq fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hs := (fc.cosh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .cosh (d * (a + b * I.ln v))) p * ((P.pow (1 + ((P.pow v (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p)⁻¹ *
      (P.pow v (b * d * p))⁻¹)) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (factor_deriv K fc ht hs (base_deriv fc _ a b d hx.1.2) hx.1.2 hS
    hwt (A.ne_zero _ _ hwt) (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply, fc.sinh_exp, fc.cosh_exp]
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (b * d * p)).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + ((P.pow t (2 * b * d))⁻¹ * (I.exp (2 * a * d))⁻¹)) p = W at *
  generalize P.pow t (b * d * p) = Z at *
  field_simp
  ring

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real := by
  refine ⟨by simp [Supported, rule24.heads], fun E _ => rule24_recF (.realWith E) (PowerAlg.realWith E) (.realWith E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := FunCalc.realWith E
  simp [rule24, DefinedF, evalF, fc.cosh_def] at h
  obtain ⟨-, h0, h2⟩ := h
  have hv : HasPowers (Interp.real.withExt E) (PowerExt.realWith E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [base_eq fc hv, ← one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := defined_of_eq_mul (z := 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := Real.exp (d * (a + b * Real.log v)) * 2⁻¹) (by positivity) (by
    have := fc.cosh_exp (d * (a + b * Real.log v))
    refine this.trans ?_
    change (Real.exp _ + (Real.exp _)⁻¹) * _ = _
    field_simp)
  exact hw

theorem rule24_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule24.conditions rule24.body rule24.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule24, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, base_varies (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2, fc.exp_ne]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← base_eq fc hv]
    simp [evalF, K.pow_neg_one]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex := by
  refine ⟨by simp [Supported, rule24.heads], fun E _ => ⟨rule24_cut E, ?_⟩⟩
  refine rule24_recF (.complexWith E) (PowerAlg.complexWith E) (.complexWith E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
  have K := PowerCalc.complexWith E
  simp [evalF, K.pow_neg_one] at h2
  exact ⟨h1, evalF_cutAway _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rule41_recF (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedF I P (Function.update env "x" v) F' →
      DefinedF I P (Function.update env "x" v) rule41.body ∧ evalF I P (Function.update env "x" v) F' =
        evalF I P (Function.update env "x" v) rule41.body ∧ HasPowers I P v ∧
        P.powDefined (1 + (I.exp (-(2 * env "a" * env "d")) * P.pow v (-(2 * env "b" * env "d")))) (env "p")) :
    AntiderivRecHoldsF I P "x" rule41.conditions F' rule41.result rule41.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rule41, DefinedF, evalF, recEnv, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨hp _, ⟨hp _, hw⟩, hG.mono fun v h => .inl (A.ne_zero _ _ h.2)⟩, fun Φ hΦ =>
    ⟨⟨⟨hF, hp _, hw⟩, hp _, hG.mono fun v h => .inl (A.ne_zero _ _ (h.1.2 _).1)⟩, ?_⟩⟩
  have hS := hF.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, HasPowers I P v → 1 + (I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d))) =
      1 + 1 * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [base_eq' fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hc : I.fn .cosh (d * (a + b * I.ln t)) ≠ 0 := fc.sech_ne _ hF.1.2.self_of_nhds
  have hs := ((fc.cosh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)).fun_inv hc
  have hfn : ∀ u, I.fn .sech u = (I.fn .cosh u)⁻¹ := fc.sech_eq
  simp only [hfn] at hS ⊢
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .cosh (d * (a + b * I.ln v)))⁻¹ p * P.pow (1 + (I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d)))) p *
      (P.pow v (-(b * d * p)))⁻¹) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (factor_deriv' K fc ht hs (base_deriv fc _ a b d hx.1.2) hx.1.2 hS
    hwt (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply] at hc ⊢
      rw [fc.cosh_exp] at hc ⊢
      rw [fc.sinh_exp]
      generalize I.exp (d * (a + b * I.ln t)) = X at *
      have e1 : (X + X⁻¹) * 2⁻¹ = (X ^ 2 + 1) * (2 * X)⁻¹ := by field_simp
      rw [e1] at hc ⊢
      have hc' := left_ne_zero_of_mul hc
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (-(b * d * p))).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + (I.exp (-(2 * a * d)) * P.pow t (-(2 * b * d)))) p = W at *
  generalize P.pow t (-(b * d * p)) = Z at *
  field_simp
  ring

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real := by
  refine ⟨by simp [Supported, rule41.heads], fun E _ => rule41_recF (.realWith E) (PowerAlg.realWith E) (.realWith E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := FunCalc.realWith E
  simp [rule41, DefinedF, evalF] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have hv : HasPowers (Interp.real.withExt E) (PowerExt.realWith E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [base_eq' fc hv, ← one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := defined_of_mul_eq (z := 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := 2 * (Real.exp (d * (a + b * Real.log v)))⁻¹) (by positivity) (by
    have hc := fc.sech_ne _ h1
    have e := fc.cosh_exp (d * (a + b * Real.log v))
    change _ = (Real.exp _ + (Real.exp _)⁻¹) * _ at e
    rw [show (Interp.real.withExt E).fn .sech _ = _ from fc.sech_eq _]
    change (Interp.real.withExt E).fn .cosh (d * (a + b * Real.log v)) ≠ 0 at hc
    rw [show (Interp.real.withExt E).ln v = Real.log v from rfl]
    have e1 : 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹ =
        2 * (Real.exp (d * (a + b * Real.log v)))⁻¹ * (Interp.real.withExt E).fn .cosh (d * (a + b * Real.log v)) := by
      rw [e]
      field_simp
    rw [e1]
    field_simp)
  exact hw

theorem rule41_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule41.conditions rule41.body rule41.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule41, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, base_varies (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← base_eq' fc hv]
    simp [evalF]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex := by
  refine ⟨by simp [Supported, rule41.heads], fun E _ => ⟨rule41_cut E, ?_⟩⟩
  refine rule41_recF (.complexWith E) (PowerAlg.complexWith E) (.complexWith E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
  have K := PowerCalc.complexWith E
  simp [evalF] at h2
  exact ⟨h1, evalF_cutAway _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rule42_recF (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedF I P (Function.update env "x" v) F' →
      DefinedF I P (Function.update env "x" v) rule42.body ∧ evalF I P (Function.update env "x" v) F' =
        evalF I P (Function.update env "x" v) rule42.body ∧ HasPowers I P v ∧
        P.powDefined (1 + -(I.exp (-(2 * env "a" * env "d")) * P.pow v (-(2 * env "b" * env "d")))) (env "p")) :
    AntiderivRecHoldsF I P "x" rule42.conditions F' rule42.result rule42.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rule42, DefinedF, evalF, recEnv, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨hp _, ⟨hp _, hw⟩, hG.mono fun v h => .inl (A.ne_zero _ _ h.2)⟩, fun Φ hΦ =>
    ⟨⟨⟨hF, hp _, hw⟩, hp _, hG.mono fun v h => .inl (A.ne_zero _ _ (h.1.2 _).1)⟩, ?_⟩⟩
  have hS := hF.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, HasPowers I P v → 1 + -(I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d))) =
      1 + (-1) * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [base_eq' fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hc : I.fn .sinh (d * (a + b * I.ln t)) ≠ 0 := fc.csch_ne _ hF.1.2.self_of_nhds
  have hs := ((fc.sinh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)).fun_inv hc
  have hfn : ∀ u, I.fn .csch u = (I.fn .sinh u)⁻¹ := fc.csch_eq
  simp only [hfn] at hS ⊢
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .sinh (d * (a + b * I.ln v)))⁻¹ p * P.pow (1 + -(I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d)))) p *
      (P.pow v (-(b * d * p)))⁻¹) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (factor_deriv' K fc ht hs (base_deriv fc _ a b d hx.1.2) hx.1.2 hS
    hwt (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply] at hc ⊢
      rw [fc.sinh_exp] at hc ⊢
      rw [fc.cosh_exp]
      generalize I.exp (d * (a + b * I.ln t)) = X at *
      have e1 : (X - X⁻¹) * 2⁻¹ = (X ^ 2 - 1) * (2 * X)⁻¹ := by field_simp
      rw [e1] at hc ⊢
      have hc' := left_ne_zero_of_mul hc
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (-(b * d * p))).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + -(I.exp (-(2 * a * d)) * P.pow t (-(2 * b * d)))) p = W at *
  generalize P.pow t (-(b * d * p)) = Z at *
  field_simp
  ring

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real := by
  refine ⟨by simp [Supported, rule42.heads], fun E _ => rule42_recF (.realWith E) (PowerAlg.realWith E) (.realWith E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := FunCalc.realWith E
  simp [rule42, DefinedF, evalF] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have hv : HasPowers (Interp.real.withExt E) (PowerExt.realWith E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [base_eq' fc hv, ← neg_one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := defined_of_mul_eq (z := 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := 2 * (Real.exp (d * (a + b * Real.log v)))⁻¹) (by positivity) (by
    have hc := fc.csch_ne _ h1
    have e := fc.sinh_exp (d * (a + b * Real.log v))
    change _ = (Real.exp _ - (Real.exp _)⁻¹) * _ at e
    rw [show (Interp.real.withExt E).fn .csch _ = _ from fc.csch_eq _]
    change (Interp.real.withExt E).fn .sinh (d * (a + b * Real.log v)) ≠ 0 at hc
    rw [show (Interp.real.withExt E).ln v = Real.log v from rfl]
    have e1 : 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹ =
        2 * (Real.exp (d * (a + b * Real.log v)))⁻¹ * (Interp.real.withExt E).fn .sinh (d * (a + b * Real.log v)) := by
      rw [e]
      field_simp
      ring
    rw [e1]
    field_simp)
  exact hw

theorem rule42_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule42.conditions rule42.body rule42.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule42, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, base_varies (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← base_eq' fc hv]
    simp [evalF]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex := by
  refine ⟨by simp [Supported, rule42.heads], fun E _ => ⟨rule42_cut E, ?_⟩⟩
  refine rule42_recF (.complexWith E) (PowerAlg.complexWith E) (.complexWith E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
  have K := PowerCalc.complexWith E
  simp [evalF] at h2
  exact ⟨h1, evalF_cutAway _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rule47_recF (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedF I P (Function.update env "x" v) F' →
      DefinedF I P (Function.update env "x" v) rule47.body ∧ evalF I P (Function.update env "x" v) F' =
        evalF I P (Function.update env "x" v) rule47.body ∧ HasPowers I P v ∧
        P.powDefined (1 + (I.exp (-(2 * env "a" * env "d")) * P.pow v (-(2 * env "b" * env "d")))) (env "p")) :
    AntiderivRecHoldsF I P "x" rule47.conditions F' rule47.result rule47.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rule47, DefinedF, evalF, recEnv, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨⟨hF.1, hp _⟩, ⟨hp _, hw⟩, hG.mono fun v h => .inl (A.ne_zero _ _ h.2)⟩, fun Φ hΦ =>
    ⟨⟨⟨hF.2, hp _, hw⟩, hp _, hG.mono fun v h => .inl (A.ne_zero _ _ (h.1.2 _).1)⟩, ?_⟩⟩
  have hS := hF.2.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, HasPowers I P v → 1 + (I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d))) =
      1 + 1 * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [base_eq' fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hc : I.fn .cosh (d * (a + b * I.ln t)) ≠ 0 := fc.sech_ne _ hF.2.1.2.self_of_nhds
  have hs := ((fc.cosh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)).fun_inv hc
  have hfn : ∀ u, I.fn .sech u = (I.fn .cosh u)⁻¹ := fc.sech_eq
  simp only [hfn] at hS ⊢
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .cosh (d * (a + b * I.ln v)))⁻¹ p * P.pow (1 + (I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d)))) p *
      (P.pow v (-(b * d * p)))⁻¹) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (factor_deriv' K fc ht hs (base_deriv fc _ a b d hx.1.2) hx.1.2 hS
    hwt (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply] at hc ⊢
      rw [fc.cosh_exp] at hc ⊢
      rw [fc.sinh_exp]
      generalize I.exp (d * (a + b * I.ln t)) = X at *
      have e1 : (X + X⁻¹) * 2⁻¹ = (X ^ 2 + 1) * (2 * X)⁻¹ := by field_simp
      rw [e1] at hc ⊢
      have hc' := left_ne_zero_of_mul hc
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (-(b * d * p))).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + (I.exp (-(2 * a * d)) * P.pow t (-(2 * b * d)))) p = W at *
  generalize P.pow t (-(b * d * p)) = Z at *
  field_simp
  ring

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real := by
  refine ⟨by simp [Supported, rule47.heads], fun E _ => rule47_recF (.realWith E) (PowerAlg.realWith E) (.realWith E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := FunCalc.realWith E
  simp [rule47, DefinedF, evalF] at h
  obtain ⟨-, ⟨h0, h1⟩, h2⟩ := h
  have hv : HasPowers (Interp.real.withExt E) (PowerExt.realWith E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [base_eq' fc hv, ← one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := defined_of_mul_eq (z := 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := 2 * (Real.exp (d * (a + b * Real.log v)))⁻¹) (by positivity) (by
    have hc := fc.sech_ne _ h1
    have e := fc.cosh_exp (d * (a + b * Real.log v))
    change _ = (Real.exp _ + (Real.exp _)⁻¹) * _ at e
    rw [show (Interp.real.withExt E).fn .sech _ = _ from fc.sech_eq _]
    change (Interp.real.withExt E).fn .cosh (d * (a + b * Real.log v)) ≠ 0 at hc
    rw [show (Interp.real.withExt E).ln v = Real.log v from rfl]
    have e1 : 1 + 1 * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹ =
        2 * (Real.exp (d * (a + b * Real.log v)))⁻¹ * (Interp.real.withExt E).fn .cosh (d * (a + b * Real.log v)) := by
      rw [e]
      field_simp
    rw [e1]
    field_simp)
  exact hw

theorem rule47_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule47.conditions rule47.body rule47.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule47, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, base_varies (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← base_eq' fc hv]
    simp [evalF]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex := by
  refine ⟨by simp [Supported, rule47.heads], fun E _ => ⟨rule47_cut E, ?_⟩⟩
  refine rule47_recF (.complexWith E) (PowerAlg.complexWith E) (.complexWith E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
  have K := PowerCalc.complexWith E
  simp [evalF] at h2
  exact ⟨h1, evalF_cutAway _ _, .complex h2.2.2, .inl h2.1.2⟩

/-- `F'` is the integrand, where the powers of `x` and of the new base have a value. -/
theorem rule48_recF (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedF I P (Function.update env "x" v) F' →
      DefinedF I P (Function.update env "x" v) rule48.body ∧ evalF I P (Function.update env "x" v) F' =
        evalF I P (Function.update env "x" v) rule48.body ∧ HasPowers I P v ∧
        P.powDefined (1 + -(I.exp (-(2 * env "a" * env "d")) * P.pow v (-(2 * env "b" * env "d")))) (env "p")) :
    AntiderivRecHoldsF I P "x" rule48.conditions F' rule48.result rule48.integrals := by
  intro env hcs t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF' hcs
  simp [rule48, DefinedF, evalF, recEnv, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, P.powDefined v q := fun q => hG.mono fun v h => (h.1.2 q).1
  have hw := hG.mono fun v h => h.2
  refine ⟨⟨⟨hF.1, hp _⟩, ⟨hp _, hw⟩, hG.mono fun v h => .inl (A.ne_zero _ _ h.2)⟩, fun Φ hΦ =>
    ⟨⟨⟨hF.2, hp _, hw⟩, hp _, hG.mono fun v h => .inl (A.ne_zero _ _ (h.1.2 _).1)⟩, ?_⟩⟩
  have hS := hF.2.2.self_of_nhds
  obtain ⟨hx, hwt⟩ := hG.self_of_nhds
  have ht := hx.1.1
  have hW : ∀ v, HasPowers I P v → 1 + -(I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d))) =
      1 + (-1) * (I.exp (d * (a + b * I.ln v)) ^ 2)⁻¹ := fun v h => by rw [base_eq' fc h]; ring
  have hE := fc.exp_ne (d * (a + b * I.ln t))
  have hc : I.fn .sinh (d * (a + b * I.ln t)) ≠ 0 := fc.csch_ne _ hF.2.1.2.self_of_nhds
  have hs := ((fc.sinh _).comp t (((hx.1.2.const_mul b).const_add a).const_mul d)).fun_inv hc
  have hfn : ∀ u, I.fn .csch u = (I.fn .sinh u)⁻¹ := fc.csch_eq
  simp only [hfn] at hS ⊢
  rw [hW t hx] at hwt
  have hκ : HasDerivAt (fun v => P.pow (I.fn .sinh (d * (a + b * I.ln v)))⁻¹ p * P.pow (1 + -(I.exp (-(2 * a * d)) * P.pow v (-(2 * b * d)))) p *
      (P.pow v (-(b * d * p)))⁻¹) 0 t := by
    refine HasDerivAt.congr_of_eventuallyEq (factor_deriv' K fc ht hs (base_deriv fc _ a b d hx.1.2) hx.1.2 hS
    hwt (q := b * d) ?_)
      (hG.mono fun v h => by dsimp only [Function.comp_apply]; rw [hW v h.1, (h.1.2 _).2])
    · simp only [Function.comp_apply] at hc ⊢
      rw [fc.sinh_exp] at hc ⊢
      rw [fc.cosh_exp]
      generalize I.exp (d * (a + b * I.ln t)) = X at *
      have e1 : (X - X⁻¹) * 2⁻¹ = (X ^ 2 - 1) * (2 * X)⁻¹ := by field_simp
      rw [e1] at hc ⊢
      have hc' := left_ne_zero_of_mul hc
      field_simp
      ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  have h1 := A.ne_zero _ _ (hx.2 (-(b * d * p))).1
  have h2 := A.ne_zero _ _ hwt
  rw [← hW t hx] at h2
  generalize P.pow (1 + -(I.exp (-(2 * a * d)) * P.pow t (-(2 * b * d)))) p = W at *
  generalize P.pow t (-(b * d * p)) = Z at *
  field_simp
  ring

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real := by
  refine ⟨by simp [Supported, rule48.heads], fun E _ => rule48_recF (.realWith E) (PowerAlg.realWith E) (.realWith E) fun env v h => ⟨h, rfl, ?_⟩⟩
  have fc := FunCalc.realWith E
  simp [rule48, DefinedF, evalF] at h
  obtain ⟨-, ⟨h0, h1⟩, h2⟩ := h
  have hv : HasPowers (Interp.real.withExt E) (PowerExt.realWith E) v := .real h0
  refine ⟨hv, ?_⟩
  rw [base_eq' fc hv, ← neg_one_mul (_ ^ 2)⁻¹]
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  have hw := defined_of_mul_eq (z := 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹) h2
      (k := 2 * (Real.exp (d * (a + b * Real.log v)))⁻¹) (by positivity) (by
    have hc := fc.csch_ne _ h1
    have e := fc.sinh_exp (d * (a + b * Real.log v))
    change _ = (Real.exp _ - (Real.exp _)⁻¹) * _ at e
    rw [show (Interp.real.withExt E).fn .csch _ = _ from fc.csch_eq _]
    change (Interp.real.withExt E).fn .sinh (d * (a + b * Real.log v)) ≠ 0 at hc
    rw [show (Interp.real.withExt E).ln v = Real.log v from rfl]
    have e1 : 1 + (-1) * (Real.exp (d * (a + b * Real.log v)) ^ 2)⁻¹ =
        2 * (Real.exp (d * (a + b * Real.log v)))⁻¹ * (Interp.real.withExt E).fn .sinh (d * (a + b * Real.log v)) := by
      rw [e]
      field_simp
      ring
    rw [e1]
    field_simp)
  exact hw

theorem rule48_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule48.conditions rule48.body rule48.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule48, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, base_varies (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    simp [DefinedF, evalF, hv.2]
  · have hv : HasPowers (Interp.complex.withExt E) (PowerExt.complexWith E) v := .complex h
    rw [← base_eq' fc hv]
    simp [evalF]

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex := by
  refine ⟨by simp [Supported, rule48.heads], fun E _ => ⟨rule48_cut E, ?_⟩⟩
  refine rule48_recF (.complexWith E) (PowerAlg.complexWith E) (.complexWith E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
  have K := PowerCalc.complexWith E
  simp [evalF] at h2
  exact ⟨h1, evalF_cutAway _ _, .complex h2.2.2, .inl h2.1.2⟩

end

end OSR.Rubi.S6_7_8
