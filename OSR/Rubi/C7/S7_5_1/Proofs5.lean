module

public import OSR.Rubi.C7.S7_5_1.Stated2
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1, rule 16: a real form

The printed result has `1/√(-c² x²)` before the integral of `u/(x √(-1 - c² x²))`; neither root is
ever real.  With the opposite signs under both roots their product changes its sign. -/

namespace OSR.Rubi.S7_5_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 7.5.1 #16 with real roots:
`(a + b arccsch (c x)) u + b c x/√(c² x²) ∫ u/(x √(1 + c² x²))` with `u = ∫ (d + e x²)^p`. -/
def rule16_real_form : CRule := {rule16 with
  id := rule16.id ++ "_real_form"
  offCutComplex := []
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1"))
    (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))
      (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))) (.var "I2"))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e")
      (.pow (.var "x") (.int 2)))) (.var "p"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1)
      (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)))
        (.int (-1)))))]}

def rule16_real_form.heads : List OSR.HeadSem := []

theorem hasDerivAt_arsinh_inv {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun v => Real.arsinh (c * v)⁻¹)
      (-(c * t * (√(c ^ 2 * t ^ 2))⁻¹) * (t * √(1 + c ^ 2 * t ^ 2))⁻¹) t := by
  have h1 : c * t ≠ 0 := mul_ne_zero hc ht
  have h2 : 0 < (c * t) ^ 2 := by positivity
  have h3 : 0 < 1 + (c * t) ^ 2 := by positivity
  have dl : HasDerivAt (fun v => c * v) c t := by simpa using (hasDerivAt_id t).const_mul c
  refine ((dl.fun_inv h1).arsinh).congr_deriv ?_
  have e1 : 1 + ((c * t)⁻¹) ^ 2 = (1 + (c * t) ^ 2) / (c * t) ^ 2 := by
    field_simp
    ring
  have s1 := Real.sqrt_pos.2 h2
  have s2 := Real.sqrt_pos.2 h3
  have q1 := Real.sq_sqrt h2.le
  rw [smul_eq_mul, e1, Real.sqrt_div h3.le, ← mul_pow]
  generalize √(1 + (c * t) ^ 2) = r at *
  generalize √((c * t) ^ 2) = s at *
  field_simp
  rw [q1]
  ring

theorem rule16_real_form_v2fractional_real :
    CRule.HoldsFX rule16_real_form.heads rule16_real_form .real := by
  refine ⟨by simp [Supported, rule16_real_form.heads], fun E _ => ?_⟩
  change AntiderivSharedHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" [] rule16.body
    rule16_real_form.result rule16_real_form.integrals
  intro env _ t hF Φ hΦ
  have K := PowerCalc.realWith E
  have h1 := hΦ _ (List.mem_cons_self ..)
  have h2 := hΦ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  clear hΦ
  simp [rule16_real_form, rule16, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt,
    Interp.real, intValue?_two_real, intValue?_neg_one_real, recEnv] at hF h1 h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨hF1, hF2⟩ := hF
  have near : ∀ᶠ v in 𝓝 t, c ≠ 0 ∧ v ≠ 0 := hF2.mono fun v hv =>
    mul_ne_zero_iff.1 (ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2)
  obtain ⟨hc, ht⟩ := near.self_of_nhds
  have p1 : ∀ v : ℝ, 0 < 1 + c ^ 2 * v ^ 2 := fun v => by positivity
  have p2 : ∀ v : ℝ, v ≠ 0 → 0 < c ^ 2 * v ^ 2 := fun v hv => by positivity
  refine ⟨⟨hF1, .of_forall fun v => (p1 v).le,
    near.mono fun v hv => .inl ⟨hv.2, (Real.sqrt_pos.2 (p1 v)).ne'⟩⟩,
    ⟨hF2, .of_forall fun v => by positivity,
      near.mono fun v hv => .inl (Real.sqrt_pos.2 (p2 v hv.2)).ne'⟩, ?_⟩
  have dA := ((hasDerivAt_arsinh_inv hc ht).const_mul b).const_add a
  have dK := h2.const_mul (b * c * (t * (√(c ^ 2 * t ^ 2))⁻¹))
  refine (((dA.fun_mul h1).fun_add dK).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [sign_eventually (d := c ^ 2) (by positivity) ht] with v hv
    rw [← hv, mul_inv, mul_comm c⁻¹]
    ring
  · rw [mul_inv t, mul_inv c, mul_comm c⁻¹]
    ring

end OSR.Rubi.S7_5_1
