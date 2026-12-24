module

public import OSR.Rubi.C7.S7_3_4.Proofs11
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RePolyLogArctanh

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: `(a + b arctanh(c x))/(x √(d + e x²))` over ℝ on both sides of 0 (core v2 layout, docs/core-v2.md)

RUBI's result contains `arctanh(w)` and `PolyLog[2, w]` with `w = √(1 - c x)/√(1 + c x)`. Over ℝ they have a
value for `w < 1` only, which is `c x > 0`. With their real parts the formula holds wherever the integrand
has a value: there `w ≠ 1`, because `x ≠ 0`. -/

namespace OSR.Rubi.S7_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

/-- The real parts of `arctanh y` and of `Li₂(-y) - Li₂(y)` for `y = √(1 + κ x) / √(1 - κ x)`. -/
theorem re_ratio_deriv (E : Ext ℝ) {κ t : ℝ} (h : OffRootCuts (Interp.real.withExt E) (κ * t))
    (h0 : κ * t ≠ 0) :
    (0 < sqrtRatio (Interp.real.withExt E) (κ * t) ∧ sqrtRatio (Interp.real.withExt E) (κ * t) ≠ 1) ∧
    HasDerivAt (fun v => 2⁻¹ * Real.log ((1 + sqrtRatio (Interp.real.withExt E) (κ * v)) *
        (1 + -sqrtRatio (Interp.real.withExt E) (κ * v))⁻¹))
      (-(2⁻¹ * t⁻¹ * ((Interp.real.withExt E).root (1 + κ * t) 2 *
        (Interp.real.withExt E).root (1 + -(κ * t)) 2)⁻¹)) t ∧
    HasDerivAt (fun v => realPolyLog 2 (-sqrtRatio (Interp.real.withExt E) (κ * v)) -
        rePolyLogValue 2 (sqrtRatio (Interp.real.withExt E) (κ * v)))
      (-(2 * (2⁻¹ * Real.log ((1 + sqrtRatio (Interp.real.withExt E) (κ * t)) *
        (1 + -sqrtRatio (Interp.real.withExt E) (κ * t))⁻¹)) * (κ * (1 - (κ * t) ^ 2)⁻¹))) t := by
  obtain ⟨d, n, hz, e1, e2⟩ := sqrtRatio_deriv (invCalc_realWith E) two_ne_zero h
  have p0 : 0 ≤ sqrtRatio (Interp.real.withExt E) (κ * t) :=
    mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _))
  have q := hz
  rw [show 1 - (κ * t) ^ 2 = (1 + κ * t) * (1 + -(κ * t)) by ring] at q
  have q1 := left_ne_zero_of_mul q
  have q2 := right_ne_zero_of_mul q
  have k0 := left_ne_zero_of_mul h0
  have t0 := right_ne_zero_of_mul h0
  have p1 : sqrtRatio (Interp.real.withExt E) (κ * t) ≠ 1 := fun h => h0 (by
    rw [h] at e1
    linear_combination -e1 / 2)
  have p2 := lt_of_le_of_ne p0 n.symm
  have m1 : 1 + sqrtRatio (Interp.real.withExt E) (κ * t) ≠ 0 := by positivity
  have m2 : 1 + -sqrtRatio (Interp.real.withExt E) (κ * t) ≠ 0 := fun h => p1 (by linear_combination -h)
  refine ⟨⟨p2, p1⟩, ?_, ?_⟩
  · refine ((((d.const_add 1).fun_mul ((d.fun_neg.const_add 1).fun_inv m2)).log
      (mul_ne_zero m1 (inv_ne_zero m2))).const_mul 2⁻¹).congr_deriv ?_
    have e3 : 1 - sqrtRatio (Interp.real.withExt E) (κ * t) ^ 2 =
        -(2 * (κ * t)) * (1 + -(κ * t))⁻¹ := by
      field_simp
      linear_combination -e1
    have e4 : 1 - (κ * t) ^ 2 = sqrtRatio (Interp.real.withExt E) (κ * t) ^ 2 * (1 + -(κ * t)) ^ 2 := by
      linear_combination -(1 + -(κ * t)) * e1
    have e5 : sqrtRatio (Interp.real.withExt E) (κ * t) * (κ * (1 - (κ * t) ^ 2)⁻¹) *
        (1 - sqrtRatio (Interp.real.withExt E) (κ * t) ^ 2)⁻¹ =
          -(2⁻¹ * t⁻¹ * (sqrtRatio (Interp.real.withExt E) (κ * t) * (1 + -(κ * t)))⁻¹) := by
      rw [e3, e4]
      generalize sqrtRatio (Interp.real.withExt E) (κ * t) = y at *
      field_simp
    rw [← e2, ← e5]
    generalize sqrtRatio (Interp.real.withExt E) (κ * t) = y at *
    rw [show 1 - y ^ 2 = (1 + y) * (1 + -y) by ring]
    field_simp
    ring
  · have g1 := ((hasDerivAt_realPolyLog 2 (by linarith) (neg_ne_zero.2 n)).comp t d.fun_neg)
    have g2 := (hasDerivAt_rePolyLogValue_two p1 n).comp t d
    refine (g1.fun_sub g2).congr_deriv ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, realPolyLog_one (by linarith), Real.log_mul m1 (inv_ne_zero m2),
      Real.log_inv]
    generalize sqrtRatio (Interp.real.withExt E) (κ * t) = y at *
    rw [sub_neg_eq_add, sub_eq_add_neg 1 y]
    field_simp
    ring

/-- `rule91` over ℝ with the real parts of `arctanh(w)` and `PolyLog[2, w]`. -/
def rule91_corrected : CRule := {rule91 with
  id := rule91.id ++ "_corrected"
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .root (.var "d") (.int 2)) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1)))))) (.int (-1)))))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .root (.var "d") (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1))))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .root (.var "d") (.int 2)) (.int (-1)))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.int (-1))))]))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rule91_corrected.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.rePolyLog]

theorem rule91_corrected_v2fractional_real :
    CRule.HoldsFX rule91_corrected.heads rule91_corrected .real := by
  refine ⟨by simp [Supported, rule91_corrected.heads, Heads.polyLog, Heads.rePolyLog],
    fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have ic := invCalc_realWith E
  have pl := PolyLogCalc.real (E := E) fun h hm => hE h (by
    rw [List.mem_singleton.1 hm]
    exact List.mem_cons_self)
  have rl := readsRePolyLog (by simp [rule91_corrected.heads]) hE
  have hc := ne_of_condF hcs "c" (by simp [rule91_corrected, rule91])
  simp [rule91_corrected, rule91, CondF, DefinedF, evalF, K.pow_two] at hcs
  obtain ⟨he, hd, -, -, -⟩ := hcs
  have hd : 0 < env "d" := hd
  simp [rule91_corrected, rule91, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom, rl.head,
    rl.dom, K.pow_neg_one, K.pow_two, absDefined_real, ln_abs_real, lnDefined_abs_real] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hA, hr, hq0⟩ := hF
  have hq := hq0.mono fun v h => h.elim And.left fun h => left_ne_zero_of_mul (K.ne_zero _ _ h)
  have hx0 : t ≠ 0 := hq.self_of_nhds
  have h1 : ∀ᶠ v in 𝓝 t, -1 < c * v ∧ c * v < 1 := hA
  have h2 : ∀ r : ℝ, 0 < r → (Interp.real.withExt E).rootDefined r 2 ∧
      (Interp.real.withExt E).root r 2 ≠ 0 := fun r hr =>
    ⟨⟨(intValue?_eq _ _).2 (by norm_num), hr.le⟩, (Real.sqrt_pos.2 hr).ne'⟩
  have ho : ∀ᶠ v in 𝓝 t, OffRootCuts (Interp.real.withExt E) (-c * v) :=
    h1.mono fun v h => ⟨h2 _ (by linarith [h.2]), h2 _ (by linarith [h.1])⟩
  have e1 : (Interp.real.withExt E).root (d + e * t ^ 2) 2 = (Interp.real.withExt E).root d 2 *
      ((Interp.real.withExt E).root (1 + -c * t) 2 * (Interp.real.withExt E).root (1 + -(-c * t)) 2) := by
    have h := h1.self_of_nhds
    change √(d + e * t ^ 2) = √d * (√(1 + -c * t) * √(1 + -(-c * t)))
    rw [← Real.sqrt_mul (by linarith [h.2]), ← Real.sqrt_mul hd.le]
    congr 1
    linear_combination t ^ 2 * he
  have key : ∀ v, (Interp.real.withExt E).root (1 + -(c * v)) 2 *
      ((Interp.real.withExt E).root (1 + c * v) 2)⁻¹ =
        sqrtRatio (Interp.real.withExt E) (-c * v) := fun v => by simp [sqrtRatio]
  have hy : ∀ᶠ v in 𝓝 t, 0 < sqrtRatio (Interp.real.withExt E) (-c * v) ∧
      sqrtRatio (Interp.real.withExt E) (-c * v) ≠ 1 := (ho.and hq).mono fun v h =>
    (re_ratio_deriv E h.1 (mul_ne_zero (neg_ne_zero.2 hc) h.2)).1
  simp only [key] at *
  obtain ⟨-, H1, H2⟩ := re_ratio_deriv E ho.self_of_nhds (mul_ne_zero (neg_ne_zero.2 hc) hx0)
  have H3 := (arctanh_mul ic hA.self_of_nhds).2.congr_deriv (g' := c * (1 - (-c * t) ^ 2)⁻¹) (by
    rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (-c * t) ^ 2) by ring, inv_neg]; ring)
  refine ⟨?_, ?_⟩
  · obtain ⟨d1, d2⟩ := h2 _ hd
    have d2 : ¬(Interp.real.withExt E).root d 2 = 0 ∨
        (PowerExt.realWith E).powDefined ((Interp.real.withExt E).root d 2) (-1) := .inl d2
    have f1 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined (1 + -(c * v)) 2 :=
      h1.mono fun v h => (h2 _ (by linarith [h.2])).1
    have f2 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined (1 + c * v) 2 :=
      h1.mono fun v h => (h2 _ (by linarith [h.1])).1
    have f3 : ∀ᶠ v in 𝓝 t, ¬(Interp.real.withExt E).root (1 + c * v) 2 = 0 ∨
        (PowerExt.realWith E).powDefined ((Interp.real.withExt E).root (1 + c * v) 2) (-1) :=
      h1.mono fun v h => .inl (h2 _ (by linarith [h.1])).2
    have f5 : ∀ᶠ v in 𝓝 t, ¬1 + sqrtRatio (Interp.real.withExt E) (-c * v) = 0 :=
      hy.mono fun v h => by have := h.1; positivity
    have f6 : ∀ᶠ v in 𝓝 t, ¬1 + -sqrtRatio (Interp.real.withExt E) (-c * v) = 0 :=
      hy.mono fun v h h' => h.2 (by linarith)
    have f4 : ∀ᶠ v in 𝓝 t, ¬1 + -sqrtRatio (Interp.real.withExt E) (-c * v) = 0 ∨
        (PowerExt.realWith E).powDefined (1 + -sqrtRatio (Interp.real.withExt E) (-c * v)) (-1) :=
      f6.mono fun _ h => .inl h
    have f7 : ∀ᶠ v in 𝓝 t, -sqrtRatio (Interp.real.withExt E) (-c * v) < 1 :=
      hy.mono fun v h => by linarith [h.1]
    have f8 : ∀ᶠ v in 𝓝 t, ¬sqrtRatio (Interp.real.withExt E) (-c * v) = 1 :=
      hy.mono fun v h => h.2
    repeat' first | assumption | apply And.intro
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul
    (-(2 * ((Interp.real.withExt E).root d 2)⁻¹))).fun_add
      (H2.const_mul (b * ((Interp.real.withExt E).root d 2)⁻¹))).congr_deriv ?_ |>.congr_of_eventuallyEq
        (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv ((Interp.real.withExt E).root d 2)]
  ring

end

end OSR.Rubi.S7_3_4
