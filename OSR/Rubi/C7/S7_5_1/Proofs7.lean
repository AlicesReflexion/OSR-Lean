module

public import OSR.Rubi.C7.S7_5_1.Proofs5
public import OSR.Rubi.C7.S7_5_1.Stated3

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1, release rule 26 and list rule 34: a real form

As for release rule 16 (`rule16_real_form`): neither root of the printed result is ever real, and with
the opposite signs under both roots their product changes its sign. -/

namespace OSR.Rubi.S7_5_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 7.5.1 #26 of the release with real roots:
`(a + b arccsch (c x)) u + b c x/√(c² x²) ∫ u/(x √(1 + c² x²))` with `u = ∫ (f x)^m (d + e x²)^p`. -/
def rule26_real_form : CRule := {rule26 with
  id := rule26.id ++ "_real_form"
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1"))
    (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))
      (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add
      (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1)
      (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)))
        (.int (-1)))))]}

def rule26_real_form.heads : List OSR.HeadSem := []

/-- 7.5.1 #34 of the list, which has the same integrand as #26 of the release. -/
def listRule34_real_form : CRule := {listRule34 with
  id := listRule34.id ++ "_real_form"
  result := rule26_real_form.result
  integrals := rule26_real_form.integrals}

def listRule34_real_form.heads : List OSR.HeadSem := []

theorem arccsch_by_parts_real (E : Ext ℝ) :
    AntiderivSharedHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" [] rule26.body
      rule26_real_form.result rule26_real_form.integrals := by
  intro env _ t hF Φ hΦ
  have K := PowerCalc.realWith E
  have h1 := hΦ _ (List.mem_cons_self ..)
  have h2 := hΦ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  clear hΦ
  simp [rule26_real_form, rule26, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt,
    Interp.real, intValue?_two_real, intValue?_neg_one_real, recEnv] at hF h1 h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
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

theorem rule26_real_form_v2fractional_real :
    CRule.HoldsFX rule26_real_form.heads rule26_real_form .real :=
  ⟨by simp [Supported, rule26_real_form.heads], fun E _ => arccsch_by_parts_real E⟩

theorem listRule34_real_form_v2fractional_real :
    CRule.HoldsFX listRule34_real_form.heads listRule34_real_form .real :=
  ⟨by simp [Supported, listRule34_real_form.heads], fun E _ => arccsch_by_parts_real E⟩

end OSR.Rubi.S7_5_1
