module

public import OSR.Rubi.C7.S7_3_3.Proofs3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RePolyLogArctanh

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: `(a + b arctanh(c x))^p/(d + e x)` on its whole real domain (core v2 layout, docs/core-v2.md)

RUBI's result contains `ln(y)` and `PolyLog[n, 1 - y]` with `y = 2 c (d + e x)/((c d + e) (1 + c x))`.
Over ℝ they have a value for `y > 0` only. With `ln|y|` and the real part of the polylogarithm the formula
holds wherever the integrand has a value: there `y ≠ 0`, because `d + e x ≠ 0`. -/

namespace OSR.Rubi.S7_3_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule5` over ℝ with `ln|y|` and the real part of `PolyLog[n, 1 - y]`. -/
def rule5_corrected : CRule := {rule5 with
  id := rule5.id ++ "_corrected"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2)) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rule5_corrected.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.rePolyLog]

theorem rule5_corrected_v2fractional_real :
    CRule.HoldsFX rule5_corrected.heads rule5_corrected .real := by
  refine ⟨by simp [Supported, rule5_corrected.heads, Heads.polyLog, Heads.rePolyLog],
    fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have ic := invCalc_realWith E
  have pl := PolyLogCalc.real (E := E) fun h hm => hE h (by
    rw [List.mem_singleton.1 hm]
    exact List.mem_cons_self)
  have rl := readsRePolyLog (by simp [rule5_corrected.heads]) hE
  have hc := ne_of_condF hcs "c" (by simp [rule5_corrected, rule5])
  have he := ne_of_condF hcs "e" (by simp [rule5_corrected, rule5])
  have h2 : env "c" ^ 2 * env "d" ^ 2 - env "e" ^ 2 ≠ 0 := by
    have := hcs _ (by simp only [rule5_corrected, rule5]; exact List.mem_cons_self)
    simpa [CondF, DefinedF, evalF, K.pow_two, sub_eq_add_neg] using this
  simp [rule5_corrected, rule5, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom, rl.head, rl.dom,
    K.pow_neg_one, K.pow_two, absDefined_real, ln_abs_real, lnDefined_abs_real] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨ha, hq⟩ := hF
  have hq := hq.mono fun v h => K.ne_of_closed_neg_one h
  have m1 : c * d + e ≠ 0 := fun h => h2 (by linear_combination (c * d - e) * h)
  have m2 : c * d - e ≠ 0 := fun h => h2 (by linear_combination (c * d + e) * h)
  have hh : ∀ᶠ v in 𝓝 t, 0 < 1 + c * v ∧ 0 < 1 - c * v := ha.mono fun v h => by
    have h : -1 < c * v ∧ c * v < 1 := h
    constructor <;> linarith [h.1, h.2]
  have hy : ∀ᶠ v in 𝓝 t, 2 * c * (d + e * v) * ((1 + c * v)⁻¹ * (c * d + e)⁻¹) ≠ 0 :=
    (hh.and hq).mono fun v h => mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) h.2)
      (mul_ne_zero (inv_ne_zero h.1.1.ne') (inv_ne_zero m1))
  obtain ⟨n1, n2⟩ := hh.self_of_nhds
  have l1 : ∀ v, 0 < 1 + c * v → 0 < 2 * (1 + c * v)⁻¹ := fun v h => by positivity
  refine ⟨?_, ?_⟩
  · have g1 : ∀ᶠ v in 𝓝 t, ¬1 + c * v = 0 ∨ (PowerExt.realWith E).powDefined (1 + c * v) (-1) :=
      hh.mono fun _ h => .inl h.1.ne'
    have g2 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).lnDefined (2 * (1 + c * v)⁻¹) :=
      hh.mono fun v h => l1 v h.1
    have g3 := hh.mono fun _ h => h.1
    have g4 := hh.mono fun _ h => h.1.ne'
    have g5 : ∀ᶠ v in 𝓝 t, ¬c * d + e = 0 ∧ ¬1 + c * v = 0 ∨
        (PowerExt.realWith E).powDefined ((c * d + e) * (1 + c * v)) (-1) :=
      hh.mono fun _ h => .inl ⟨m1, h.1.ne'⟩
    repeat' apply And.intro
    all_goals first | assumption | exact .inl he
  have hA : HasDerivAt (fun v => a + b * (Interp.real.withExt E).fn .arctanh (c * v))
      (b * (c * (1 - (c * t) ^ 2)⁻¹)) t :=
    (((arctanh_mul ic ha.self_of_nhds).2.const_mul b).const_add a).congr_deriv (by
      rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (c * t) ^ 2) by ring, inv_neg]; ring)
  have e0 : ∀ v, 2 * c * (1 + 0 * v) * ((1 + c * v)⁻¹ * (c * 1 + 0)⁻¹) = 2 * (1 + c * v)⁻¹ :=
    fun v => by
      simp only [mul_one, zero_mul, add_zero]
      linear_combination 2 * (1 + c * v)⁻¹ * mul_inv_cancel₀ hc
  obtain ⟨k1, k2, k3⟩ := real_shifted_arg_abs (d := 1) (e := 0) n1.ne' n2.ne' (by simpa using hc)
    (by simpa using hc) (by rw [e0]; exact (l1 t n1).ne')
  simp only [e0] at k1 k2 k3
  obtain ⟨k4, k5, k6⟩ := real_shifted_arg_abs n1.ne' n2.ne' m1 m2 hy.self_of_nhds
  have e2 : ∀ z : ℝ, 1 - (1 + -z) = z := fun z => by ring
  have H1 := pl.arctanh_sq hA (show 1 + -(2 * (1 + c * t)⁻¹) < 1 by linarith [l1 t n1]) k1 k2
    (by rw [e2]; rfl) k3
  have H2 := rePolyLog_arctanh_sq hA (fun h => hy.self_of_nhds (by linear_combination -h)) k4 k5
    (by rw [e2]) k6
  refine (((H1.fun_sub H2).mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · have h1 : e * e⁻¹ = 1 := mul_inv_cancel₀ he
    linear_combination (a + b * (Interp.real.withExt E).fn .arctanh (c * t)) ^ 2 * (d + e * t)⁻¹ * h1
  · simp only [Interp.withExt, Interp.real]
    ring

/-- `rule7` over ℝ with `ln|y|` and the real part of `PolyLog[n, 1 - y]`. -/
def rule7_corrected : CRule := {rule7 with
  id := rule7.id ++ "_corrected"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 3))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "b") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "b") (.int 3))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 4), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 4) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 3)) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.var "b") (.int 3))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 4), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 4) (.var "e")) (.int (-1)))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rule7_corrected.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.rePolyLog]

theorem rule7_corrected_v2fractional_real :
    CRule.HoldsFX rule7_corrected.heads rule7_corrected .real := by
  refine ⟨by simp [Supported, rule7_corrected.heads, Heads.polyLog, Heads.rePolyLog],
    fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have ic := invCalc_realWith E
  have pl := PolyLogCalc.real (E := E) fun h hm => hE h (by
    rw [List.mem_singleton.1 hm]
    exact List.mem_cons_self)
  have rl := readsRePolyLog (by simp [rule7_corrected.heads]) hE
  have hc := ne_of_condF hcs "c" (by simp [rule7_corrected, rule7])
  have he := ne_of_condF hcs "e" (by simp [rule7_corrected, rule7])
  have h2 : env "c" ^ 2 * env "d" ^ 2 - env "e" ^ 2 ≠ 0 := by
    have := hcs _ (by simp only [rule7_corrected, rule7]; exact List.mem_cons_self)
    simpa [CondF, DefinedF, evalF, K.pow_two, sub_eq_add_neg] using this
  have pow3 : ∀ x, (PowerExt.realWith E).pow x 3 = x ^ 3 := fun x => by
    have := K.pow_int x 3
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rule7_corrected, rule7, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom, rl.head, rl.dom,
    K.pow_neg_one, K.pow_two, pow3, absDefined_real, ln_abs_real, lnDefined_abs_real] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨ha, hq⟩ := hF
  have hq := hq.mono fun v h => K.ne_of_closed_neg_one h
  have m1 : c * d + e ≠ 0 := fun h => h2 (by linear_combination (c * d - e) * h)
  have m2 : c * d - e ≠ 0 := fun h => h2 (by linear_combination (c * d + e) * h)
  have hh : ∀ᶠ v in 𝓝 t, 0 < 1 + c * v ∧ 0 < 1 - c * v := ha.mono fun v h => by
    have h : -1 < c * v ∧ c * v < 1 := h
    constructor <;> linarith [h.1, h.2]
  have hy : ∀ᶠ v in 𝓝 t, 2 * c * (d + e * v) * ((1 + c * v)⁻¹ * (c * d + e)⁻¹) ≠ 0 :=
    (hh.and hq).mono fun v h => mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) h.2)
      (mul_ne_zero (inv_ne_zero h.1.1.ne') (inv_ne_zero m1))
  obtain ⟨n1, n2⟩ := hh.self_of_nhds
  have l1 : ∀ v, 0 < 1 + c * v → 0 < 2 * (1 + c * v)⁻¹ := fun v h => by positivity
  refine ⟨?_, ?_⟩
  · have g1 : ∀ᶠ v in 𝓝 t, ¬1 + c * v = 0 ∨ (PowerExt.realWith E).powDefined (1 + c * v) (-1) :=
      hh.mono fun _ h => .inl h.1.ne'
    have g2 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).lnDefined (2 * (1 + c * v)⁻¹) :=
      hh.mono fun v h => l1 v h.1
    have g3 := hh.mono fun _ h => h.1
    have g4 := hh.mono fun _ h => h.1.ne'
    have g5 : ∀ᶠ v in 𝓝 t, ¬c * d + e = 0 ∧ ¬1 + c * v = 0 ∨
        (PowerExt.realWith E).powDefined ((c * d + e) * (1 + c * v)) (-1) :=
      hh.mono fun _ h => .inl ⟨m1, h.1.ne'⟩
    repeat' apply And.intro
    all_goals first | assumption | exact .inl he
  have hA : HasDerivAt (fun v => a + b * (Interp.real.withExt E).fn .arctanh (c * v))
      (b * (c * (1 - (c * t) ^ 2)⁻¹)) t :=
    (((arctanh_mul ic ha.self_of_nhds).2.const_mul b).const_add a).congr_deriv (by
      rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (c * t) ^ 2) by ring, inv_neg]; ring)
  have e0 : ∀ v, 2 * c * (1 + 0 * v) * ((1 + c * v)⁻¹ * (c * 1 + 0)⁻¹) = 2 * (1 + c * v)⁻¹ :=
    fun v => by
      simp only [mul_one, zero_mul, add_zero]
      linear_combination 2 * (1 + c * v)⁻¹ * mul_inv_cancel₀ hc
  obtain ⟨k1, k2, k3⟩ := real_shifted_arg_abs (d := 1) (e := 0) n1.ne' n2.ne' (by simpa using hc)
    (by simpa using hc) (by rw [e0]; exact (l1 t n1).ne')
  simp only [e0] at k1 k2 k3
  obtain ⟨k4, k5, k6⟩ := real_shifted_arg_abs n1.ne' n2.ne' m1 m2 hy.self_of_nhds
  have e2 : ∀ z : ℝ, 1 - (1 + -z) = z := fun z => by ring
  have H1 := pl.arctanh_cube hA (show 1 + -(2 * (1 + c * t)⁻¹) < 1 by linarith [l1 t n1]) k1 k2
    (by rw [e2]; rfl) k3
  have H2 := rePolyLog_arctanh_cube hA (fun h => hy.self_of_nhds (by linear_combination -h)) k4 k5
    (by rw [e2]) k6
  refine (((H1.fun_sub H2).mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · have h1 : e * e⁻¹ = 1 := mul_inv_cancel₀ he
    linear_combination (a + b * (Interp.real.withExt E).fn .arctanh (c * t)) ^ 3 * (d + e * t)⁻¹ * h1
  · simp only [Interp.withExt, Interp.real]
    ring

end

end OSR.Rubi.S7_3_3
