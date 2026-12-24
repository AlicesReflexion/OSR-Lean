module

public import OSR.Rubi.C5.S5_1_6.Proofs12

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6, rule 37: a real form

The twin of rule 36 for the inverse cosine, with `√(-B)` for `√B`. -/

namespace OSR.Rubi.S5_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 5.1.6 #37 with `√(-B)` for `√B`, away from `x = 0`, where the result divides by zero. -/
def rule37_real_form : CRule := {rule37 with
  id := rule37.id ++ "_real_form"
  conditions := rule36_real_form.conditions
  result := .app2 .add (.app2 .mul (.var "x") rule37.body)
    (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") rule36_real_form.negRoot)
      (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))
        rule36_real_form.radicand) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := rule36_real_form.integrals
  excluded := [.var "x"]
  offCutComplex := []}

def rule37_real_form.heads : List OSR.HeadSem := []

/-- `x arccos w + x √(-B)/√(-x² B) y`, where `y` is the integral that remains. -/
theorem hasDerivAt_arccos_root {a b c d t y' : ℝ} {y : ℝ → ℝ} (hb : b ^ 2 * c = 1) (ht : t ≠ 0)
    (hS : 0 < c + d * t ^ 2) (hB : b ^ 2 * d + a ^ 2 * t ^ 2 + 2 * a * b * √(c + d * t ^ 2) < 0)
    (hy : HasDerivAt y y' t)
    (hy' : y' = t * (b * d + 2 * a * √(c + d * t ^ 2)) *
      (√(c + d * t ^ 2) * √(-(b ^ 2 * d + a ^ 2 * t ^ 2 + 2 * a * b * √(c + d * t ^ 2))))⁻¹) :
    HasDerivAt (fun v => v * Real.arccos (a * v ^ 2 + b * √(c + d * v ^ 2)) +
      v * √(-(b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * √(c + d * v ^ 2))) *
        (√(-(v ^ 2 * (b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * √(c + d * v ^ 2)))))⁻¹ * y v)
      (Real.arccos (a * t ^ 2 + b * √(c + d * t ^ 2))) t := by
  refine ((((hasDerivAt_id' t).mul_const (Real.pi / 2)).fun_sub
    (hasDerivAt_arcsin_root hb ht hS hB hy hy')).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · simp only [Real.arccos]
    ring
  · simp only [Real.arccos]
    ring

theorem rule37_real_form_v2fractional_real :
    CRule.HoldsFX rule37_real_form.heads rule37_real_form .real := by
  refine ⟨by simp [Supported, rule37_real_form.heads], fun E _ => ⟨?_, ?_⟩⟩
  · intro env hc t _ e' he'
    obtain rfl := List.mem_singleton.1 he'
    exact (eventually_ne_zero_linear 0 (b := 1) one_ne_zero t).mono fun v hv =>
      ⟨trivial, by simpa [evalF, rule37_real_form, rule37] using hv⟩
  change AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x"
    rule37_real_form.conditions (away rule37.body [.var "x"]) rule37_real_form.result
      rule37_real_form.integrals
  intro env hcs t hF
  have K := PowerCalc.realWith E
  have hF1 := hF.mono fun v hv => (definedF_away _ _ _ _ _).1 hv
  rw [evalF_away]
  clear hF
  simp [rule37_real_form, rule36_real_form, rule36_real_form.root, rule36_real_form.radicand,
    rule36_real_form.negRoot, rule37, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one,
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
  exact hasDerivAt_arccos_root hb ht hS hB hΦ (by rw [mul_inv]; ring)

end OSR.Rubi.S5_1_6
