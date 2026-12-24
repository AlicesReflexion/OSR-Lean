module

public import OSR.Rubi.C6.S6_7_8.Stated
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: `(i x)^r (h (e + f ln(g x^m)))^q sinh(d (a + b ln(c x^n)))` as two integrals

`(i x)^r (c x^n)^(±b d) / x^(r ± b d n)` has the derivative 0.  Over ℂ the branch cuts of `c x^n` and `x` are left out.
Over ℝ the powers of `x` in the result are replaced by powers of `|x|`, and the formula holds for both signs of `x`. -/

namespace OSR.Rubi.S6_7_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `g` is `x^(r + k n)` or `|x|^(r + k n)`. -/
theorem monomial_deriv [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) {i c r n k t G' : 𝕜} {g : 𝕜 → 𝕜}
    (h1 : P.powDefined (i * t) r) (h2 : P.powDefined t n) (h3 : P.powDefined (c * P.pow t n) k)
    (hg : HasDerivAt g G' t) (hG : G' = (r + k * n) * g t / t) (h0 : g t ≠ 0) :
    HasDerivAt (fun v => P.pow (i * v) r * P.pow (c * P.pow v n) k * ((g v)⁻¹ * 2⁻¹)) 0 t := by
  subst hG
  have t0 := K.ne_zero _ _ h2
  have i0 := left_ne_zero_of_mul (K.ne_zero _ _ h1)
  have c0 := left_ne_zero_of_mul (K.ne_zero _ _ h3)
  have p0 := A.ne_zero _ _ h2
  refine (((K.hasDerivAt_scale h1).fun_mul (K.hasDerivAt_comp' h3 ((K.hasDerivAt_var h2).const_mul c))).fun_mul
    ((hg.fun_inv h0).mul_const _)).congr_deriv ?_
  field_simp
  ring

theorem abs_pow_deriv {E : Ext ℝ} {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    HasDerivAt (fun v => (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) s)
      (s * (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t) s / t) t := by
  have h1 : HasDerivAt (fun v : ℝ => |v|) (|t| / t) t := by
    refine (hasDerivAt_abs ht).congr_deriv ?_
    rcases ht.lt_or_gt with h | h
    · rw [abs_of_neg h, sign_neg h]
      simp [neg_div, div_self ht]
    · rw [abs_of_pos h, sign_pos h]
      simp [div_self ht]
  have h2 := (PowerCalc.realWith E).hasDerivAt_comp' (.inl (abs_pos.2 ht) : (PowerExt.realWith E).powDefined |t| s) h1
  refine h2.congr_deriv ?_
  have := abs_ne_zero.2 ht
  change _ = s * (PowerExt.realWith E).pow |t| s / t
  field_simp

/-- `g₁` and `g₂` are `x^(r ∓ b d n)` or `|x|^(r ∓ b d n)`. -/
theorem rule29_near [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {a b c d i r n t W : 𝕜}
    {g₁ g₂ Φ₁ Φ₂ : 𝕜 → 𝕜} {G₁ G₂ : 𝕜} (h1 : P.powDefined (i * t) r) (h2 : P.powDefined t n)
    (h3 : ∀ k, P.powDefined (c * P.pow t n) k ∧ P.pow (c * P.pow t n) k = I.exp (k * I.ln (c * P.pow t n)))
    (hg₁ : HasDerivAt g₁ G₁ t) (hG₁ : G₁ = (r + -(b * d * n)) * g₁ t / t) (h₁ : g₁ t ≠ 0)
    (hg₂ : HasDerivAt g₂ G₂ t) (hG₂ : G₂ = (r + b * d * n) * g₂ t / t) (h₂ : g₂ t ≠ 0)
    (H1 : HasDerivAt Φ₁ (g₁ t * W) t) (H2 : HasDerivAt Φ₂ (g₂ t * W) t) :
    HasDerivAt (fun v => -(I.exp (-(a * d)) * P.pow (i * v) r * P.pow (c * P.pow v n) (-(b * d)) *
        ((g₁ v)⁻¹ * 2⁻¹) * Φ₁ v) + I.exp (a * d) * P.pow (i * v) r * P.pow (c * P.pow v n) (b * d) *
        ((g₂ v)⁻¹ * 2⁻¹) * Φ₂ v)
      (P.pow (i * t) r * W * I.fn .sinh (d * (a + b * I.ln (c * P.pow t n)))) t := by
  have k1 := monomial_deriv K A h1 h2 (h3 (-(b * d))).1 hg₁ (by rw [hG₁]; ring) h₁
  have k2 := monomial_deriv K A h1 h2 (h3 (b * d)).1 hg₂ hG₂ h₂
  have e1 : d * (a + b * I.ln (c * P.pow t n)) = a * d + b * d * I.ln (c * P.pow t n) := by ring
  have e2 : -(b * d) * I.ln (c * P.pow t n) = -(b * d * I.ln (c * P.pow t n)) := by ring
  refine ((((k1.const_mul (I.exp (-(a * d)))).fun_mul H1).fun_neg.fun_add
    ((k2.const_mul (I.exp (a * d))).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [fc.sinh_exp, e1, (h3 _).2, (h3 _).2, e2, fc.exp_add, fc.exp_neg, fc.exp_neg]
    have hX := fc.exp_ne (a * d)
    have hY := fc.exp_ne (b * d * I.ln (c * P.pow t n))
    generalize I.exp (a * d) = X at *
    generalize I.exp (b * d * I.ln (c * P.pow t n)) = Y at *
    field_simp
    ring
  · dsimp only
    ring

theorem rule29_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule29.conditions rule29.body rule29.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  simp [rule29, CondF, DefinedF, evalF] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v (env "n") ∧
      env "c" * (PowerExt.complexWith E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedF_cutAway_complex _ _).1 hv).1
    simp [rule29, DefinedF, evalF] at this
    exact ⟨this.2.1.1, this.2.1.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedF, evalF] using hv.1,
    Varies.congr (f := fun v => env "c" * (PowerExt.complexWith E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_var hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalF]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- `F'` is the integrand, where the powers of `x` and of `c x^n` have a value. -/
theorem rule29_recF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedF I P (Function.update env "x" v) F' →
      DefinedF I P (Function.update env "x" v) rule29.body ∧ evalF I P (Function.update env "x" v) F' =
        evalF I P (Function.update env "x" v) rule29.body ∧ (∀ k, P.powDefined v k) ∧
        ∀ k, P.powDefined (env "c" * P.pow v (env "n")) k ∧ P.pow (env "c" * P.pow v (env "n")) k =
          I.exp (k * I.ln (env "c" * P.pow v (env "n")))) :
    AntiderivRecHoldsF I P "x" rule29.conditions F' rule29.result rule29.integrals := by
  intro env _ t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF'
  simp [rule29, DefinedF, evalF, recEnv, K.pow_neg_one] at hF ⊢
  have hp : ∀ k, ∀ᶠ v in 𝓝 t, P.powDefined v k := fun k => hG.mono fun v h => h.1 k
  have hu : ∀ k, ∀ᶠ v in 𝓝 t, P.powDefined (env "c" * P.pow v (env "n")) k := fun k => hG.mono fun v h => (h.2 k).1
  have h0 : ∀ k, ∀ᶠ v in 𝓝 t, ¬P.pow v k = 0 := fun k => (hp k).mono fun v h => A.ne_zero _ _ h
  refine ⟨⟨⟨hp _, hF.1.2⟩, hp _, hF.1.2⟩, fun Φ H1 H2 => ⟨⟨⟨⟨hF.1.1, hp _, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩,
    ⟨hF.1.1, hp _, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩, ?_⟩⟩
  exact rule29_near K A fc hF.1.1.self_of_nhds (hp _).self_of_nhds hG.self_of_nhds.2
    (K.hasDerivAt_var (hp _).self_of_nhds) rfl (h0 _).self_of_nhds
    (K.hasDerivAt_var (hp _).self_of_nhds) rfl (h0 _).self_of_nhds H1 H2

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex := by
  refine ⟨by simp [Supported, rule29.heads], fun E _ => ⟨rule29_cut E, ?_⟩⟩
  refine rule29_recF (.complexWith E) (PowerAlg.complexWith E) (.complexWith E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
  simp [evalF] at h2
  exact ⟨h1, evalF_cutAway _ _, fun k => .inl h2.2.2, fun k => ⟨.inl h2.1.2,
    (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h2.1.2) k).trans (by rw [mul_comm]; rfl)⟩⟩

/-- Powers of `|x|` in place of powers of `x` in the result and in the new integrals: they have a value for both signs
of `x`. -/
def rule29_bothSigns : CRule := {rule29 with
  id := rule29.id ++ "_both_signs"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.var "a") (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  conditions := []
  offCutComplex := []}

noncomputable def rule29_bothSigns.heads : List OSR.HeadSem := []

theorem rule29_bothSigns_v2fractional_real : CRule.HoldsFX rule29_bothSigns.heads rule29_bothSigns .real := by
  refine ⟨by simp [Supported, rule29_bothSigns.heads], fun E _ env _ t hF => ?_⟩
  have K := PowerCalc.realWith E
  have A := PowerAlg.realWith E
  have fc := FunCalc.realWith E
  simp [rule29_bothSigns, rule29, DefinedF, evalF, recEnv, K.pow_neg_one, absDefined_real] at hF ⊢
  have hx : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.2.1.1.mono fun v h => K.ne_zero _ _ h
  have hp : ∀ k, ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs v) k :=
    fun k => hx.mono fun v h => .inl (abs_pos.2 h)
  have h0 : ∀ k, ∀ᶠ v in 𝓝 t, ¬(PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) k = 0 :=
    fun k => (hp k).mono fun v h => A.ne_zero _ _ h
  have hu : ∀ k, ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined
      (env "c" * (PowerExt.realWith E).pow v (env "n")) k := fun k => hF.2.1.2.mono fun v h => .inl h
  refine ⟨⟨⟨hp _, hF.1.2⟩, hp _, hF.1.2⟩, fun Φ H1 H2 => ⟨⟨⟨⟨hF.1.1, hF.2.1.1, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩,
    ⟨hF.1.1, hF.2.1.1, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩, ?_⟩⟩
  exact rule29_near K A fc hF.1.1.self_of_nhds hF.2.1.1.self_of_nhds
    (fun k => ⟨(hu k).self_of_nhds,
      (Real.rpow_def_of_pos hF.2.1.2.self_of_nhds k).trans (by rw [mul_comm]; rfl)⟩)
    (abs_pow_deriv hx.self_of_nhds _) rfl (h0 _).self_of_nhds
    (abs_pow_deriv hx.self_of_nhds _) rfl (h0 _).self_of_nhds H1 H2

/-- `g₁` and `g₂` are `x^(r ∓ b d n)` or `|x|^(r ∓ b d n)`. -/
theorem rule30_near [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {a b c d i r n t W : 𝕜}
    {g₁ g₂ Φ₁ Φ₂ : 𝕜 → 𝕜} {G₁ G₂ : 𝕜} (h1 : P.powDefined (i * t) r) (h2 : P.powDefined t n)
    (h3 : ∀ k, P.powDefined (c * P.pow t n) k ∧ P.pow (c * P.pow t n) k = I.exp (k * I.ln (c * P.pow t n)))
    (hg₁ : HasDerivAt g₁ G₁ t) (hG₁ : G₁ = (r + -(b * d * n)) * g₁ t / t) (h₁ : g₁ t ≠ 0)
    (hg₂ : HasDerivAt g₂ G₂ t) (hG₂ : G₂ = (r + b * d * n) * g₂ t / t) (h₂ : g₂ t ≠ 0)
    (H1 : HasDerivAt Φ₁ (g₁ t * W) t) (H2 : HasDerivAt Φ₂ (g₂ t * W) t) :
    HasDerivAt (fun v => (I.exp (-(a * d)) * P.pow (i * v) r * P.pow (c * P.pow v n) (-(b * d)) *
        ((g₁ v)⁻¹ * 2⁻¹) * Φ₁ v) + I.exp (a * d) * P.pow (i * v) r * P.pow (c * P.pow v n) (b * d) *
        ((g₂ v)⁻¹ * 2⁻¹) * Φ₂ v)
      (P.pow (i * t) r * W * I.fn .cosh (d * (a + b * I.ln (c * P.pow t n)))) t := by
  have k1 := monomial_deriv K A h1 h2 (h3 (-(b * d))).1 hg₁ (by rw [hG₁]; ring) h₁
  have k2 := monomial_deriv K A h1 h2 (h3 (b * d)).1 hg₂ hG₂ h₂
  have e1 : d * (a + b * I.ln (c * P.pow t n)) = a * d + b * d * I.ln (c * P.pow t n) := by ring
  have e2 : -(b * d) * I.ln (c * P.pow t n) = -(b * d * I.ln (c * P.pow t n)) := by ring
  refine ((((k1.const_mul (I.exp (-(a * d)))).fun_mul H1).fun_add
    ((k2.const_mul (I.exp (a * d))).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [fc.cosh_exp, e1, (h3 _).2, (h3 _).2, e2, fc.exp_add, fc.exp_neg, fc.exp_neg]
    have hX := fc.exp_ne (a * d)
    have hY := fc.exp_ne (b * d * I.ln (c * P.pow t n))
    generalize I.exp (a * d) = X at *
    generalize I.exp (b * d * I.ln (c * P.pow t n)) = Y at *
    field_simp
    ring
  · dsimp only
    ring

theorem rule30_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule30.conditions rule30.body rule30.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  simp [rule30, CondF, DefinedF, evalF] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v (env "n") ∧
      env "c" * (PowerExt.complexWith E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedF_cutAway_complex _ _).1 hv).1
    simp [rule30, DefinedF, evalF] at this
    exact ⟨this.2.1.1, this.2.1.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedF, evalF] using hv.1,
    Varies.congr (f := fun v => env "c" * (PowerExt.complexWith E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_var hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalF]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- `F'` is the integrand, where the powers of `x` and of `c x^n` have a value. -/
theorem rule30_recF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (fc : FunCalc I) {F' : Expr}
    (hB : ∀ (env : String → 𝕜) (v : 𝕜), DefinedF I P (Function.update env "x" v) F' →
      DefinedF I P (Function.update env "x" v) rule30.body ∧ evalF I P (Function.update env "x" v) F' =
        evalF I P (Function.update env "x" v) rule30.body ∧ (∀ k, P.powDefined v k) ∧
        ∀ k, P.powDefined (env "c" * P.pow v (env "n")) k ∧ P.pow (env "c" * P.pow v (env "n")) k =
          I.exp (k * I.ln (env "c" * P.pow v (env "n")))) :
    AntiderivRecHoldsF I P "x" rule30.conditions F' rule30.result rule30.integrals := by
  intro env _ t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  rw [(hB env t hF'.self_of_nhds).2.1]
  clear hB hF'
  simp [rule30, DefinedF, evalF, recEnv, K.pow_neg_one] at hF ⊢
  have hp : ∀ k, ∀ᶠ v in 𝓝 t, P.powDefined v k := fun k => hG.mono fun v h => h.1 k
  have hu : ∀ k, ∀ᶠ v in 𝓝 t, P.powDefined (env "c" * P.pow v (env "n")) k := fun k => hG.mono fun v h => (h.2 k).1
  have h0 : ∀ k, ∀ᶠ v in 𝓝 t, ¬P.pow v k = 0 := fun k => (hp k).mono fun v h => A.ne_zero _ _ h
  refine ⟨⟨⟨hp _, hF.1.2⟩, hp _, hF.1.2⟩, fun Φ H1 H2 => ⟨⟨⟨⟨hF.1.1, hp _, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩,
    ⟨hF.1.1, hp _, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩, ?_⟩⟩
  exact rule30_near K A fc hF.1.1.self_of_nhds (hp _).self_of_nhds hG.self_of_nhds.2
    (K.hasDerivAt_var (hp _).self_of_nhds) rfl (h0 _).self_of_nhds
    (K.hasDerivAt_var (hp _).self_of_nhds) rfl (h0 _).self_of_nhds H1 H2

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex := by
  refine ⟨by simp [Supported, rule30.heads], fun E _ => ⟨rule30_cut E, ?_⟩⟩
  refine rule30_recF (.complexWith E) (PowerAlg.complexWith E) (.complexWith E) fun env v h => ?_
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
  simp [evalF] at h2
  exact ⟨h1, evalF_cutAway _ _, fun k => .inl h2.2.2, fun k => ⟨.inl h2.1.2,
    (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h2.1.2) k).trans (by rw [mul_comm]; rfl)⟩⟩

/-- Powers of `|x|` in place of powers of `x` in the result and in the new integrals: they have a value for both signs
of `x`. -/
def rule30_bothSigns : CRule := {rule30 with
  id := rule30.id ++ "_both_signs"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.var "a") (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  conditions := []
  offCutComplex := []}

noncomputable def rule30_bothSigns.heads : List OSR.HeadSem := []

theorem rule30_bothSigns_v2fractional_real : CRule.HoldsFX rule30_bothSigns.heads rule30_bothSigns .real := by
  refine ⟨by simp [Supported, rule30_bothSigns.heads], fun E _ env _ t hF => ?_⟩
  have K := PowerCalc.realWith E
  have A := PowerAlg.realWith E
  have fc := FunCalc.realWith E
  simp [rule30_bothSigns, rule30, DefinedF, evalF, recEnv, K.pow_neg_one, absDefined_real] at hF ⊢
  have hx : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.2.1.1.mono fun v h => K.ne_zero _ _ h
  have hp : ∀ k, ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs v) k :=
    fun k => hx.mono fun v h => .inl (abs_pos.2 h)
  have h0 : ∀ k, ∀ᶠ v in 𝓝 t, ¬(PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) k = 0 :=
    fun k => (hp k).mono fun v h => A.ne_zero _ _ h
  have hu : ∀ k, ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined
      (env "c" * (PowerExt.realWith E).pow v (env "n")) k := fun k => hF.2.1.2.mono fun v h => .inl h
  refine ⟨⟨⟨hp _, hF.1.2⟩, hp _, hF.1.2⟩, fun Φ H1 H2 => ⟨⟨⟨⟨hF.1.1, hF.2.1.1, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩,
    ⟨hF.1.1, hF.2.1.1, hu _⟩, hp _, (h0 _).mono fun v h => .inl h⟩, ?_⟩⟩
  exact rule30_near K A fc hF.1.1.self_of_nhds hF.2.1.1.self_of_nhds
    (fun k => ⟨(hu k).self_of_nhds,
      (Real.rpow_def_of_pos hF.2.1.2.self_of_nhds k).trans (by rw [mul_comm]; rfl)⟩)
    (abs_pow_deriv hx.self_of_nhds _) rfl (h0 _).self_of_nhds
    (abs_pow_deriv hx.self_of_nhds _) rfl (h0 _).self_of_nhds H1 H2

end

end OSR.Rubi.S6_7_8
