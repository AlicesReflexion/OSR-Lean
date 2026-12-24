module

public import OSR.Rubi.C3.S3_5.Stated
public import OSR.Rubi.C3.S3_5.Stated6
public import OSR.Toolkit.BranchCutDirect
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LogarithmParts
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: rules with `a x^m + b ln(c x^n)^q` -/

namespace OSR.Rubi.S3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} {a b c m n q t : 𝕜}

/-- The derivative of `ln (c x ^ n)`. -/
theorem deriv_ln_power (K : PowerCalc I P) (L : LogCalc I) (hn : P.powDefined t n)
    (hl : I.lnDefined (c * P.pow t n)) : HasDerivAt (fun x => I.ln (c * P.pow x n)) (n * t⁻¹) t :=
  deriv_ln_of_logDeriv L (logDeriv_const_mul c (logDeriv_pow K
    ((hasDerivAt_id' t).congr_deriv (mul_inv_cancel₀ (K.ne_zero _ _ hn)).symm) hn)) hl

/-- The derivative of `a x ^ m + b ln (c x ^ n) ^ q`. -/
theorem deriv_power_add_ln (K : PowerCalc I P) (L : LogCalc I) (hm : P.powDefined t m) (hn : P.powDefined t n)
    (hl : I.lnDefined (c * P.pow t n)) (hq : P.powDefined (I.ln (c * P.pow t n)) q) :
    HasDerivAt (fun x => a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q)
      ((a * m * P.pow t m + b * n * q * P.pow (I.ln (c * P.pow t n)) (q - 1)) * t⁻¹) t := by
  refine (((K.deriv t m hm).const_mul a).fun_add
    (((K.deriv _ q hq).comp t (deriv_ln_power K L hn hl)).const_mul b)).congr_deriv ?_
  rw [K.pow_sub_one m (K.ne_zero _ _ hm)]
  field_simp
end

/-- `a x ^ m + b ln (c x ^ n) ^ q` is not constant near any point. -/
theorem varies_power_add_ln {E : Ext ℂ} {a b c m n q t : ℂ} (hb : b ≠ 0) (hn : n ≠ 0) (hq : q ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, (offLogPower E).powDefined v m ∧ (offLogPower E).powDefined v n ∧
      (offLog E).lnDefined (c * (offLogPower E).pow v n) ∧
        (offLogPower E).powDefined ((offLog E).ln (c * (offLogPower E).pow v n)) q) :
    Varies t fun v => a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q := by
  have K := (Laws.offLog E).pow
  have L := Toolkit.LogCalc.offLog E
  have A := PowerAlg.offLog E
  have hD := h.mono fun v w => deriv_power_add_ln (a := a) (b := b) K L w.1 w.2.1 w.2.2.1 w.2.2.2
  refine .of_nonconstant (hD.mono fun _ w => w.differentiableAt) fun hc => ?_
  have step : ∀ {f f' : ℂ → ℂ}, (∀ᶠ v in 𝓝 t, HasDerivAt f (f' v) v) → (∀ᶠ v in 𝓝 t, f v = f t) →
      ∀ᶠ v in 𝓝 t, f' v = 0 := fun hf hc => by
    filter_upwards [hf, eventually_eventually_nhds.2 hc] with v h1 h2
    exact h1.unique ((hasDerivAt_const v _).congr_of_eventuallyEq h2)
  have h1 : ∀ᶠ v in 𝓝 t, a * m * (offLogPower E).pow v m +
      b * n * q * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) (q - 1) = 0 := by
    filter_upwards [step hD hc, h] with v h1 w
    exact (mul_eq_zero.1 h1).resolve_right (inv_ne_zero (K.ne_zero _ _ w.1))
  have h2 := step (h.mono fun v w => deriv_power_add_ln (a := a * m) (b := b * n * q) K L w.1 w.2.1 w.2.2.1
    (by simpa [sub_eq_add_neg] using K.shift_defined _ _ (-1) w.2.2.2)) (h1.mono fun v w => w.trans h1.self_of_nhds.symm)
  have h3 : ∀ᶠ v in 𝓝 t, m * (offLog E).ln (c * (offLogPower E).pow v n) = (q - 1) * n := by
    filter_upwards [h1, h2, h] with v h1 h2 w
    have x0 := K.ne_zero _ _ w.1
    have l0 := K.ne_zero _ _ w.2.2.2
    have p0 := A.ne_zero _ _ w.2.2.2
    have h2 := (mul_eq_zero.1 h2).resolve_right (inv_ne_zero x0)
    rw [K.pow_sub_one _ l0] at h1 h2
    rw [K.pow_sub_one _ l0] at h2
    have h4 : b * n * q * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q *
        (m * (offLog E).ln (c * (offLogPower E).pow v n) - (q - 1) * n) = 0 := by
      field_simp at h1 h2
      linear_combination (m * (offLog E).ln (c * (offLogPower E).pow v n) ) * h1 - h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hn) hq) p0))
  have h4 := (step (h.mono fun v w => (deriv_ln_power K L w.2.1 w.2.2.1).const_mul m)
    (h3.mono fun v w => w.trans h3.self_of_nhds.symm)).self_of_nhds
  have w := h.self_of_nhds
  have m0 : m = 0 := (mul_eq_zero.1 h4).resolve_right (mul_ne_zero hn (inv_ne_zero (K.ne_zero _ _ w.1)))
  have h5 := h1.self_of_nhds
  rw [K.pow_sub_one _ (K.ne_zero _ _ w.2.2.2), m0] at h5
  simp [hb, hn, hq, A.ne_zero _ _ w.2.2.2, K.ne_zero _ _ w.2.2.2] at h5

/-- The cuts of `ln (a x ^ m + b ln (c x ^ n) ^ q)`: those of the inner and of the outer logarithm. -/
theorem cutThin_power_add_ln {E : Ext ℂ} {cs : List Cond} {F : Expr}
    (h1 : [((.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) : Expr)].all (ThinShape cs "x" F) = true)
    (h2 : ∀ env : String → ℂ, (∀ c ∈ cs, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) →
      env "b" ≠ 0 ∧ env "n" ≠ 0 ∧ env "q" ≠ 0)
    (h3 : ∀ env : String → ℂ, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env F →
      (offLogPower E).powDefined (env "x") (env "m") ∧ (offLogPower E).powDefined (env "x") (env "n") ∧
        (offLogPower E).powDefined ((offLog E).ln (env "c" * (offLogPower E).pow (env "x") (env "n"))) (env "q")) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F
      [(.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))] :=
  cutThin_cons (cutThin_of_moves h1) <| cutThin_of_varies fun env hcs t hF e he => by
    obtain rfl := List.mem_singleton.1 he
    obtain ⟨hb, hn, hq⟩ := h2 env hcs
    have hF := hF.mono fun v h => (definedF_cutAway_complex F _).1 h
    have h4 := hF.mono fun v h => And.intro (h3 _ h.1).1 (And.intro (h3 _ h.1).2.1
      (And.intro (h.2 (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (List.mem_singleton_self _)).2 (h3 _ h.1).2.2))
    simp [evalF, -eventually_and] at h4
    refine ⟨h4.mono fun v w => ?_, (varies_power_add_ln (a := env "a") hb hn hq h4).congr fun v => ?_⟩
    · simp [DefinedF, evalF]
      exact ⟨w.1, ⟨w.2.1, Complex.slitPlane_ne_zero w.2.2.1⟩, w.2.2.2⟩
    · simp [evalF]
      rfl

/-- RUBI 3.5 #14, off the branch cuts. -/
theorem rule21_v2fractional_complex : rule21.HoldsFX rule21.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule21.heads])
    (fun E _ => cutThin_power_add_ln (by decide) (fun env hcs => by
      simp [rule21, CondF, DefinedF, evalF] at hcs
      tauto) fun env hF => by
      simp [rule21, DefinedF, evalF] at hF
      tauto) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    simp [rule21, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q) = 0 ∨ (offLogPower E).powDefined (v * (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) (-1)) → (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1
    have D := deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.1.1.1 w.1.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => (offLog E).ln (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) ((a * (offLogPower E).pow t m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow t n)) q)⁻¹ * _) t :=
      chain (f := fun v => (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) (L.ln _ hD.self_of_nhds.1) D
    have e1 : (offLogPower E).pow t (m + -1) = (offLogPower E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    refine ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.1.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.1.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine ((E1.mul_const (b * n * q)⁻¹).fun_add (hΦ.const_mul (a * m * (b * n * q)⁻¹)).fun_neg).congr_deriv ?_
    rw [e1]
    obtain ⟨hb, hn, hq⟩ := hcs.2
    field_simp
    ring

/-- RUBI 3.5 #14, with `ln |·|` over ℝ. -/
theorem rule21_real_form_v2fractional_real : rule21_real_form.HoldsFX rule21_real_form.heads .real :=
  ⟨by simp [Supported, rule21_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule21_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q) = 0 ∨ (PowerExt.realWith E).powDefined (v * (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) (-1)) → (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1
    have D := deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.1.1.1 w.1.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => Real.log (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) ((a * (PowerExt.realWith E).pow t m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow t n)) q)⁻¹ * _) t :=
      chain (f := fun v => (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) (Real.hasDerivAt_log w0) D
    have e1 : (PowerExt.realWith E).pow t (m + -1) = (PowerExt.realWith E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    refine ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.1.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.1.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine ((E1.mul_const (b * n * q)⁻¹).fun_add (hΦ.const_mul (a * m * (b * n * q)⁻¹)).fun_neg).congr_deriv ?_
    rw [e1]
    obtain ⟨hb, hn, hq⟩ := hcs.2
    field_simp
    ring⟩

/-- RUBI 3.5 #17, off the branch cuts. -/
theorem rule24_v2fractional_complex : rule24.HoldsFX rule24.heads .complex :=
  holdsFX_offCut_result (by decide) (by simp [Supported, rule24.heads])
    (fun E _ => cutThin_power_add_ln (by decide) (fun env hcs => by
      simp [rule24, CondF, DefinedF, evalF] at hcs
      tauto) fun env hF => by
      simp [rule24, DefinedF, evalF] at hF
      tauto) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    simp [rule24, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q) = 0 ∨ (offLogPower E).powDefined (v * (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) (-1)) → (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => (offLog E).ln (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) ((a * (offLogPower E).pow t m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow t n)) q)⁻¹ * _) t :=
      chain (f := fun v => (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) (L.ln _ hD.self_of_nhds.1) D
    have e1 : (offLogPower E).pow t (m + -1) = (offLogPower E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    have hd : d = a * e * m * (b * n * q)⁻¹ := by
      have h1 := hcs.2.1
      obtain ⟨b0, n0, q0⟩ := hcs.2.2
      field_simp
      linear_combination -h1
    refine ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩
    refine ((E1.const_mul e).mul_const (b * n * q)⁻¹).congr_deriv ?_
    rw [hd]
    obtain ⟨hb, hn, hq⟩ := hcs.2.2
    field_simp

/-- RUBI 3.5 #17, with `ln |·|` over ℝ. -/
theorem rule24_real_form_v2fractional_real : rule24_real_form.HoldsFX rule24_real_form.heads .real :=
  ⟨by simp [Supported, rule24_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule24_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q) = 0 ∨ (PowerExt.realWith E).powDefined (v * (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) (-1)) → (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => Real.log (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) ((a * (PowerExt.realWith E).pow t m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow t n)) q)⁻¹ * _) t :=
      chain (f := fun v => (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) (Real.hasDerivAt_log w0) D
    have e1 : (PowerExt.realWith E).pow t (m + -1) = (PowerExt.realWith E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    have hd : d = a * e * m * (b * n * q)⁻¹ := by
      have h1 := hcs.2.1
      obtain ⟨b0, n0, q0⟩ := hcs.2.2
      field_simp
      linear_combination -h1
    refine ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩
    refine ((E1.const_mul e).mul_const (b * n * q)⁻¹).congr_deriv ?_
    rw [hd]
    obtain ⟨hb, hn, hq⟩ := hcs.2.2
    field_simp⟩

/-- RUBI 3.5 #18, off the branch cuts. -/
theorem rule25_v2fractional_complex : rule25.HoldsFX rule25.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule25.heads])
    (fun E _ => cutThin_power_add_ln (by decide) (fun env hcs => by
      simp [rule25, CondF, DefinedF, evalF] at hcs
      tauto) fun env hF => by
      simp [rule25, DefinedF, evalF] at hF
      tauto) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    simp [rule25, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r, env "u" = u at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q) = 0 ∨ (offLogPower E).powDefined (v * (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) (-1)) → (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => (offLog E).ln (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) ((a * (offLogPower E).pow t m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow t n)) q)⁻¹ * _) t :=
      chain (f := fun v => (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) (L.ln _ hD.self_of_nhds.1) D
    have e1 : (offLogPower E).pow t (m + -1) = (offLogPower E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    have hd : d = a * e * m * (b * n * q)⁻¹ := by
      have h1 := hcs.2.1
      obtain ⟨b0, n0, q0⟩ := hcs.2.2
      field_simp
      linear_combination -h1
    refine ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine (((E1.const_mul e).mul_const (b * n * q)⁻¹).fun_add hΦ).congr_deriv ?_
    rw [hd]
    obtain ⟨hb, hn, hq⟩ := hcs.2.2
    field_simp
    ring

/-- RUBI 3.5 #18, with `ln |·|` over ℝ. -/
theorem rule25_real_form_v2fractional_real : rule25_real_form.HoldsFX rule25_real_form.heads .real :=
  ⟨by simp [Supported, rule25_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule25_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r, env "u" = u at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q) = 0 ∨ (PowerExt.realWith E).powDefined (v * (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) (-1)) → (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => Real.log (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) ((a * (PowerExt.realWith E).pow t m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow t n)) q)⁻¹ * _) t :=
      chain (f := fun v => (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) (Real.hasDerivAt_log w0) D
    have e1 : (PowerExt.realWith E).pow t (m + -1) = (PowerExt.realWith E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    have hd : d = a * e * m * (b * n * q)⁻¹ := by
      have h1 := hcs.2.1
      obtain ⟨b0, n0, q0⟩ := hcs.2.2
      field_simp
      linear_combination -h1
    refine ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine (((E1.const_mul e).mul_const (b * n * q)⁻¹).fun_add hΦ).congr_deriv ?_
    rw [hd]
    obtain ⟨hb, hn, hq⟩ := hcs.2.2
    field_simp
    ring⟩

/-- RUBI 3.5 #19, off the branch cuts. -/
theorem rule26_v2fractional_complex : rule26.HoldsFX rule26.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule26.heads])
    (fun E _ => cutThin_power_add_ln (by decide) (fun env hcs => by
      simp [rule26, CondF, DefinedF, evalF] at hcs
      tauto) fun env hF => by
      simp [rule26, DefinedF, evalF] at hF
      tauto) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    simp [rule26, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q) = 0 ∨ (offLogPower E).powDefined (v * (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) (-1)) → (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => (offLog E).ln (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) ((a * (offLogPower E).pow t m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow t n)) q)⁻¹ * _) t :=
      chain (f := fun v => (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q)) (L.ln _ hD.self_of_nhds.1) D
    have e1 : (offLogPower E).pow t (m + -1) = (offLogPower E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    refine ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, hD] with v w z
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      have h4 := z.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine (((E1.const_mul e).mul_const (b * n * q)⁻¹).fun_add (hΦ.const_mul ((b * d * n * q + -(a * e * m)) * (b * n * q)⁻¹))).congr_deriv ?_
    rw [e1]
    obtain ⟨hb, hn, hq⟩ := hcs.2
    field_simp
    ring

/-- RUBI 3.5 #19, with `ln |·|` over ℝ. -/
theorem rule26_real_form_v2fractional_real : rule26_real_form.HoldsFX rule26_real_form.heads .real :=
  ⟨by simp [Supported, rule26_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule26_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
    obtain rfl := hcs.1
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q) = 0 ∨ (PowerExt.realWith E).powDefined (v * (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) (-1)) → (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.2.1.2.1.1
    have D := deriv_power_add_ln (a := a) (b := b) K L w.2.1.1 w.2.1.2.1.1 w.2.1.2.1.2 w.2.1.2.2
    have w0 := W0 t w.2.2
    have E1 : HasDerivAt (fun v => Real.log (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) ((a * (PowerExt.realWith E).pow t m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow t n)) q)⁻¹ * _) t :=
      chain (f := fun v => (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q)) (Real.hasDerivAt_log w0) D
    have e1 : (PowerExt.realWith E).pow t (m + -1) = (PowerExt.realWith E).pow t m * t⁻¹ := by
      rw [← sub_eq_add_neg, K.pow_sub_one _ t0, div_eq_mul_inv]
    rw [sub_eq_add_neg] at E1
    refine ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF] with v w
      have h1 := W0 v w.2.2
      have h2 := K.shift_defined _ _ (-1) w.2.1.1
      have h3 := K.ne_zero _ _ w.2.1.2.1.1
      simp only [Int.cast_neg, Int.cast_one] at h2
      tauto, ?_⟩⟩
    refine (((E1.const_mul e).mul_const (b * n * q)⁻¹).fun_add (hΦ.const_mul ((b * d * n * q + -(a * e * m)) * (b * n * q)⁻¹))).congr_deriv ?_
    rw [e1]
    obtain ⟨hb, hn, hq⟩ := hcs.2
    field_simp
    ring⟩

/-- RUBI 3.5 #22, over ℝ. -/
theorem rule29_v2fractional_real : rule29.HoldsFX rule29.heads .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule29, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "q" = q at *
    obtain ⟨h1, h2, a0, n0⟩ := hcs
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q) = 0 ∨ (PowerExt.realWith E).powDefined (v * (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q) ^ 2) (-1)) → (a * (PowerExt.realWith E).pow v m + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => pow_ne_zero_iff two_ne_zero |>.1 (right_ne_zero_of_mul (K.ne_zero _ _ h))
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1
    have l0 := K.ne_zero _ _ w.1.2.2
    have w0 := W0 t w.2.2
    have D := (deriv_power_add_ln (a := a) (b := b) K L w.1.1.1 w.1.2.1.1 w.1.2.1.2 w.1.2.2).const_mul (a * n)
    rw [K.pow_sub_one _ l0] at D
    refine ⟨hF.mono fun v w => ⟨w.1.2.1, w.2.1, ?_⟩, ?_⟩
    · exact .inl ⟨⟨a0, n0⟩, W0 v w.2.2⟩
    refine (((deriv_ln_power K L w.1.2.1.1 w.1.2.1.2).const_mul d).fun_mul
      (D.fun_inv (mul_ne_zero (mul_ne_zero a0 n0) w0))).congr_deriv ?_
    have he : e = -(d * m) * n⁻¹ := by field_simp; linear_combination h1
    have hf : f = -(b * d * (q + -1)) * a⁻¹ := by field_simp; linear_combination h2
    rw [he, hf]
    field_simp
    ring⟩

/-- RUBI 3.5 #22, off the branch cut. -/
theorem rule29_v2fractional_complex : rule29.HoldsFX rule29.heads .complex :=
  holdsFX_offCut_result (by decide) (by simp [Supported, rule29.heads])
    (fun E _ => cutThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    simp [rule29, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "q" = q at *
    obtain ⟨h1, h2, a0, n0⟩ := hcs
    have W0 : ∀ v, (¬v = 0 ∧ ¬(a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q) = 0 ∨ (offLogPower E).powDefined (v * (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q) ^ 2) (-1)) → (a * (offLogPower E).pow v m + b * (offLogPower E).pow ((offLog E).ln (c * (offLogPower E).pow v n)) q) ≠ 0 :=
      fun v h => h.elim (·.2) fun h => pow_ne_zero_iff two_ne_zero |>.1 (right_ne_zero_of_mul (K.ne_zero _ _ h))
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1
    have l0 := K.ne_zero _ _ w.1.2.2
    have w0 := W0 t w.2.2
    have D := (deriv_power_add_ln (a := a) (b := b) K L w.1.1.1 w.1.2.1.1 w.1.2.1.2 w.1.2.2).const_mul (a * n)
    rw [K.pow_sub_one _ l0] at D
    refine ⟨hF.mono fun v w => ⟨w.1.2.1, w.2.1, ?_⟩, ?_⟩
    · exact .inl ⟨⟨a0, n0⟩, W0 v w.2.2⟩
    refine (((deriv_ln_power K L w.1.2.1.1 w.1.2.1.2).const_mul d).fun_mul
      (D.fun_inv (mul_ne_zero (mul_ne_zero a0 n0) w0))).congr_deriv ?_
    have he : e = -(d * m) * n⁻¹ := by field_simp; linear_combination h1
    have hf : f = -(b * d * (q + -1)) * a⁻¹ := by field_simp; linear_combination h2
    rw [he, hf]
    field_simp
    ring

/-- RUBI 3.5 #2, with `ln |·|` over ℝ. -/
theorem rule4_real_form_v2fractional_real : rule4_real_form.HoldsFX rule4_real_form.heads .real :=
  ⟨by simp [Supported, rule4_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule4_real_form, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1.1
    have l0 := K.ne_zero _ _ w.1.1.2
    have D1 := deriv_ln_power K L w.1.1.1.1 w.1.1.1.2
    have D2 := deriv_ln_of_logDeriv L (logDeriv_const_mul c (logDeriv_pow K
      (D1.congr_deriv (mul_inv_cancel_left₀ l0 _).symm) w.1.1.2)) w.1.2
    refine ⟨hF.mono fun v w => ⟨⟨⟨w.1.1.1, w.1⟩, .inl hcs⟩, ne_zero_of_or K w.2⟩, ?_⟩
    refine (((D1.fun_mul ((D2.const_mul b).const_add a)).mul_const n⁻¹).fun_add ((Real.hasDerivAt_log t0).const_mul (b * p)).fun_neg).congr_deriv ?_
    field_simp
    ring⟩

/-- RUBI 3.5 #2, off the branch cuts. -/
theorem rule4_v2fractional_complex : rule4.HoldsFX rule4.heads .complex :=
  holdsFX_offCut_result (by decide) (by simp [Supported, rule4.heads])
    (fun E _ => cutThin_cons (cutThin_ln_pow (by decide) (by decide)) (cutThin_of_varies fun env _ t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun v => by simp [DefinedF], by simpa [evalF, rule4] using Varies.var t⟩)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    simp [rule4, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
    have w := hF.self_of_nhds
    have t0 : t ≠ 0 := K.ne_zero _ _ w.1.1.1.1
    have l0 := K.ne_zero _ _ w.1.1.2
    obtain ⟨-, -, n0, p0⟩ := hcs
    have D1 := deriv_ln_power K L w.1.1.1.1 w.1.1.1.2
    have D2 := deriv_ln_of_logDeriv L (logDeriv_const_mul c (logDeriv_pow K
      (D1.congr_deriv (mul_inv_cancel_left₀ l0 _).symm) w.1.1.2)) w.1.2
    refine ⟨by filter_upwards [hF, hD] with v w z; exact ⟨⟨⟨w.1.1.1, w.1⟩, .inl n0⟩, z.1⟩, ?_⟩
    refine (((D1.fun_mul ((D2.const_mul b).const_add a)).mul_const n⁻¹).fun_add ((L.ln _ hD.self_of_nhds.1).const_mul (b * p)).fun_neg).congr_deriv ?_
    field_simp
    ring

end OSR.Rubi.S3_5
