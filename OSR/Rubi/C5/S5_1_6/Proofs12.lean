module

public import OSR.Rubi.C5.S5_1_6.Stated
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6, rule 36: a real form

With `B = b² d + a² x² + 2 a b √(c + d x²)` the printed result has `√B/√(-x² B)`.  The arcsine is
real where `-x² B` is positive, and there `√B` is not real.  `√(-B)` is, in the result and in the
integral that remains. -/

namespace OSR.Rubi.S5_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `√(c + d x²)`. -/
def rule36_real_form.root : Expr :=
  .app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)

/-- `B = b² d + a² x² + 2 a b √(c + d x²)`. -/
def rule36_real_form.radicand : Expr :=
  .app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d"))
    (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) rule36_real_form.root)

/-- `√(-B)`. -/
def rule36_real_form.negRoot : Expr :=
  .app2 .root (.app2 .mul (.int (-1)) rule36_real_form.radicand) (.int 2)

/-- 5.1.6 #36 with `√(-B)` for `√B`, away from `x = 0`, where the result divides by zero. -/
def rule36_real_form : CRule := {rule36 with
  id := rule36.id ++ "_real_form"
  conditions := [.eq (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.int 1),
    .or (.ne (.var "a") (.int 0)) (.ne (.var "d") (.int 0))]
  result := .app2 .add (.app2 .mul (.var "x") rule36.body) (.app2 .mul (.int (-1))
    (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") rule36_real_form.negRoot)
      (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))
        rule36_real_form.radicand) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.var "x") (.app2 .add
      (.app2 .mul (.var "b") (.var "d"))
      (.app2 .mul (.app2 .mul (.int 2) (.var "a")) rule36_real_form.root)))
    (.pow (.app2 .mul rule36_real_form.root rule36_real_form.negRoot) (.int (-1))))]
  excluded := [.var "x"]
  offCutComplex := []}

def rule36_real_form.heads : List OSR.HeadSem := []

/-- `c + d x²` is positive for `x ≠ 0` if it is not negative near `x` and not constantly zero. -/
theorem quadratic_pos_of_near {c d x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0)
    (h : ∀ᶠ v in 𝓝 x, 0 ≤ c + d * v ^ 2) : 0 < c + d * x ^ 2 := by
  rcases eq_or_ne d 0 with rfl | hd
  · have := h.self_of_nhds
    simp only [zero_mul, add_zero] at this ⊢
    exact lt_of_le_of_ne this hc.symm
  · exact (quadratic_pos hc hd h).self_of_nhds

section

variable {a b c d t : ℝ}

/-- The derivative of the argument `w = a x² + b √(c + d x²)` of the arcsine. -/
theorem hasDerivAt_argument (hS : 0 < c + d * t ^ 2) :
    HasDerivAt (fun v => a * v ^ 2 + b * √(c + d * v ^ 2))
      (t * (b * d + 2 * a * √(c + d * t ^ 2)) * (√(c + d * t ^ 2))⁻¹) t := by
  have hS0 := Real.sqrt_pos.2 hS
  have dq : HasDerivAt (fun v => c + d * v ^ 2) (d * (2 * t)) t :=
    (((hasDerivAt_pow 2 t).const_mul d).const_add c).congr_deriv (by simp)
  refine (((hasDerivAt_pow 2 t).const_mul a).fun_add ((dq.sqrt hS.ne').const_mul b)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  generalize √(c + d * t ^ 2) = s at hS0 ⊢
  field_simp
  ring

/-- `1 - w² = -x² B`. -/
theorem one_sub_argument_sq (hb : b ^ 2 * c = 1) {v : ℝ} (hv : 0 ≤ c + d * v ^ 2) :
    1 - (a * v ^ 2 + b * √(c + d * v ^ 2)) ^ 2 =
      -(v ^ 2 * (b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * √(c + d * v ^ 2))) := by
  have h := Real.sq_sqrt hv
  linear_combination -hb - b ^ 2 * h

/-- `B < 0` for `x ≠ 0` where the arcsine is defined. -/
theorem radicand_neg (hb : b ^ 2 * c = 1) (ha : a ≠ 0 ∨ d ≠ 0) (ht : t ≠ 0) (hS : 0 < c + d * t ^ 2)
    (hw : ∀ᶠ v in 𝓝 t, -1 ≤ a * v ^ 2 + b * √(c + d * v ^ 2) ∧ a * v ^ 2 + b * √(c + d * v ^ 2) ≤ 1) :
    b ^ 2 * d + a ^ 2 * t ^ 2 + 2 * a * b * √(c + d * t ^ 2) < 0 := by
  have hS0 := Real.sqrt_pos.2 hS
  have t2 : 0 < t ^ 2 := by positivity
  have h1 := hw.self_of_nhds
  have h2 : 0 ≤ 1 - (a * t ^ 2 + b * √(c + d * t ^ 2)) ^ 2 := by nlinarith [h1.1, h1.2]
  rw [one_sub_argument_sq hb hS.le] at h2
  refine lt_of_le_of_ne (by nlinarith) fun h0 => ?_
  -- otherwise `w² = 1` is a maximum, `w' = 0`, and `B = a² x²`
  have h3 : (a * t ^ 2 + b * √(c + d * t ^ 2)) ^ 2 = 1 := by
    have := one_sub_argument_sq (a := a) hb hS.le
    rw [h0] at this
    linarith
  have h4 : IsLocalMax (fun v => (a * v ^ 2 + b * √(c + d * v ^ 2)) ^ 2) t :=
    hw.mono fun v hv => by
      dsimp only
      rw [h3]
      nlinarith [hv.1, hv.2]
  have h5 := h4.hasDerivAt_eq_zero ((hasDerivAt_argument hS).fun_pow 2)
  have h6 : a * t ^ 2 + b * √(c + d * t ^ 2) ≠ 0 := by
    intro h
    rw [h] at h3
    norm_num at h3
  have h7 : b * d + 2 * a * √(c + d * t ^ 2) = 0 := by
    simpa [h6, ht, hS0.ne'] using h5
  have h8 : a ^ 2 * t ^ 2 = 0 := by linear_combination h0 - b * h7
  have a0 : a = 0 := by simpa [ht] using h8
  have d0 : d ≠ 0 := ha.resolve_left (not_not.2 a0)
  have b0 : b ≠ 0 := by rintro rfl; simp at hb
  exact mul_ne_zero b0 d0 (by simpa [a0] using h7)

/-- `x arcsin w - x √(-B)/√(-x² B) y`, where `y` is the integral that remains. -/
theorem hasDerivAt_arcsin_root {y' : ℝ} {y : ℝ → ℝ} (hb : b ^ 2 * c = 1) (ht : t ≠ 0)
    (hS : 0 < c + d * t ^ 2) (hB : b ^ 2 * d + a ^ 2 * t ^ 2 + 2 * a * b * √(c + d * t ^ 2) < 0)
    (hy : HasDerivAt y y' t)
    (hy' : y' = t * (b * d + 2 * a * √(c + d * t ^ 2)) *
      (√(c + d * t ^ 2) * √(-(b ^ 2 * d + a ^ 2 * t ^ 2 + 2 * a * b * √(c + d * t ^ 2))))⁻¹) :
    HasDerivAt (fun v => v * Real.arcsin (a * v ^ 2 + b * √(c + d * v ^ 2)) +
      -(v * √(-(b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * √(c + d * v ^ 2))) *
        (√(-(v ^ 2 * (b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * √(c + d * v ^ 2)))))⁻¹ * y v))
      (Real.arcsin (a * t ^ 2 + b * √(c + d * t ^ 2))) t := by
  have hS0 := Real.sqrt_pos.2 hS
  have t2 : 0 < t ^ 2 := by positivity
  have dw := hasDerivAt_argument (a := a) (b := b) hS
  have key := one_sub_argument_sq (a := a) hb hS.le
  have near : ∀ᶠ v in 𝓝 t, v * √(-(b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * √(c + d * v ^ 2))) *
      (√(-(v ^ 2 * (b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * √(c + d * v ^ 2)))))⁻¹ =
        t * (√(1 * t ^ 2))⁻¹ := by
    have hc : ContinuousAt (fun v => b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * √(c + d * v ^ 2)) t := by
      fun_prop
    filter_upwards [sign_eventually one_pos ht, hc.eventually_lt_const hB] with v h1 h2
    rw [← h1]
    generalize b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * √(c + d * v ^ 2) = B at *
    have h3 := Real.sqrt_pos.2 (neg_pos.2 h2)
    rw [← mul_neg, Real.sqrt_mul (sq_nonneg v), one_mul, mul_inv]
    field_simp
  have dA := hasDerivAt_arcsin_of_sq dw rfl (by
    rw [key, ← mul_neg]
    exact mul_pos t2 (neg_pos.2 hB))
  have d1 := ((hasDerivAt_id' t).fun_mul dA).fun_add ((hy.const_mul (t * (√(1 * t ^ 2))⁻¹)).fun_neg)
  refine (d1.congr_of_eventuallyEq (near.mono fun v hv => by dsimp only; rw [hv])).congr_deriv ?_
  rw [key, hy', ← mul_neg, Real.sqrt_mul (sq_nonneg t), one_mul]
  have h9 := Real.sqrt_pos.2 (neg_pos.2 hB)
  generalize √(-(b ^ 2 * d + a ^ 2 * t ^ 2 + 2 * a * b * √(c + d * t ^ 2))) = r at *
  have h10 : √(t ^ 2) ≠ 0 := (Real.sqrt_pos.2 t2).ne'
  field_simp
  ring

end

theorem rule36_real_form_v2fractional_real :
    CRule.HoldsFX rule36_real_form.heads rule36_real_form .real := by
  refine ⟨by simp [Supported, rule36_real_form.heads], fun E _ => ⟨?_, ?_⟩⟩
  · intro env hc t _ e' he'
    obtain rfl := List.mem_singleton.1 he'
    exact (eventually_ne_zero_linear 0 (b := 1) one_ne_zero t).mono fun v hv =>
      ⟨trivial, by simpa [evalF, rule36_real_form, rule36] using hv⟩
  change AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x"
    rule36_real_form.conditions (away rule36.body [.var "x"]) rule36_real_form.result
      rule36_real_form.integrals
  intro env hcs t hF
  have K := PowerCalc.realWith E
  have hF1 := hF.mono fun v hv => (definedF_away _ _ _ _ _).1 hv
  rw [evalF_away]
  clear hF
  simp [rule36_real_form, rule36_real_form.root, rule36_real_form.radicand,
    rule36_real_form.negRoot, rule36, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one,
    Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real, recEnv] at hcs hF1 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hb, ha⟩ := hcs
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at hb
  have near : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ 0 < c + d * v ^ 2 ∧
      b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * √(c + d * v ^ 2) < 0 := by
    filter_upwards [hF1.1.1.eventually_nhds, hF1.1.2.1.eventually_nhds,
      hF1.1.2.2.eventually_nhds, hF1.2] with v h1 h2 h3 h4
    have h5 := quadratic_pos_of_near c0 h4 h1
    exact ⟨h4, h5, radicand_neg hb ha h4 h5 (h2.and h3)⟩
  have e1 : ∀ v S : ℝ, -(2 * a * b * S) + (-(a ^ 2 * v ^ 2) + -(b ^ 2 * d)) =
      -(b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * S) := fun v S => by ring
  simp only [e1]
  obtain ⟨ht, hS, hB⟩ := near.self_of_nhds
  have hle : ∀ᶠ v in 𝓝 t, 2 * a * b * √(c + d * v ^ 2) + b ^ 2 * d ≤ -(a ^ 2 * v ^ 2) :=
    near.mono fun v hv => by linarith [hv.2.2]
  have hm : ∀ᶠ v in 𝓝 t,
      v ^ 2 * (b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * √(c + d * v ^ 2)) < 0 :=
    near.mono fun v hv => mul_neg_of_pos_of_neg (by have := hv.1; positivity) hv.2.2
  refine ⟨⟨hF1.1.1, ⟨hF1.1.1, hle⟩, near.mono fun v hv =>
    .inl ⟨(Real.sqrt_pos.2 hv.2.1).ne', (Real.sqrt_pos.2 (neg_pos.2 hv.2.2)).ne'⟩⟩,
    fun Φ hΦ => ⟨⟨hF1.1, ⟨hF1.1.1, hle⟩, ⟨hF1.1.1, hm.mono fun v hv => hv.le⟩,
      hm.mono fun v hv => .inl (Real.sqrt_pos.2 (neg_pos.2 hv)).ne'⟩, ?_⟩⟩
  exact hasDerivAt_arcsin_root hb ht hS hB hΦ (by rw [mul_inv]; ring)

end OSR.Rubi.S5_1_6
