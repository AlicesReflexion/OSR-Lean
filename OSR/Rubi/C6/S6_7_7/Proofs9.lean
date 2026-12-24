module

public import OSR.Rubi.C6.S6_7_7.Stated
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-! # Rubi section 6.7.7: `(f - f cosh(d + e x))^n` over `sinh(d/2 + e x/2)^(2 n)` is locally constant -/

namespace OSR.Rubi.S6_7_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common Filter Topology

theorem varies_sinh (t a : ℂ) {b : ℂ} (hb : b ≠ 0) : Varies t fun v => Complex.sinh (a + b * v) := by
  have h1 : ∀ v : ℂ, HasDerivAt (fun v => a + b * v) b v := fun v =>
    (((hasDerivAt_id' v).const_mul b).const_add a).congr_deriv (by simp)
  have ha : AnalyticAt ℂ (fun v => Complex.cosh (a + b * v)) t :=
    Complex.analyticAt_iff_eventually_differentiableAt.2
      (.of_forall fun v => (h1 v).ccosh.differentiableAt)
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have h2 := (h1 t).ccosh.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h)
    have h3 := Complex.cosh_sq_sub_sinh_sq (a + b * t)
    rw [h.self_of_nhds, (mul_eq_zero.1 h2).resolve_right hb] at h3
    norm_num at h3
  · exact ⟨_, h.mono fun v hv => ⟨(h1 v).csinh, mul_ne_zero hv hb⟩⟩

theorem rule30_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule30.conditions rule30.body F'
      [((.app1 .sinh (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    AntiderivRecHoldsF I P "x" rule30.conditions F' rule30.result rule30.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule30] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  obtain ⟨hg, hc⟩ := hc
  obtain rfl : g = -f := by linear_combination hg
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have E0 := L.fn.exp_ne (d * 2⁻¹ + e * x * 2⁻¹)
  have e2 : I.exp (d + e * x) = I.exp (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rw [sq, ← L.fn.exp_add]
    congr 1
    ring
  have q := L.fn.hsq (d * 2⁻¹ + e * x * 2⁻¹)
  have c : I.fn .cosh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 + 1 := by
    rw [L.fn.cosh_exp, L.fn.sinh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  have s : I.fn .sinh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) := by
    rw [L.fn.sinh_exp, L.fn.sinh_exp, L.fn.cosh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  refine ⟨⟨hF1, L.sinh_defined _, hz⟩, ⟨⟨⟨hf, u0⟩, hF2⟩, ⟨L.sinh_defined _, w0⟩, hz⟩, ?_, ?_⟩
  · rw [c] at u0 ⊢
    rw [s]
    generalize I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) = C at *
    generalize I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) = S at *
    have f0 : f ≠ 0 := by
      rintro rfl
      exact u0 (by ring)
    rw [show f + -f * (2 * S ^ 2 + 1) = -2 * f * S ^ 2 by ring]
    field_simp
    ring
  · generalize P.pow (I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹)) (2 * n) = X1 at *
    field_simp

theorem rule30_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule30.conditions rule30.body rule30.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule30] at hc'
  simp only [rule30, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by
      slope_values [rule30]
      trivial, (varies_sinh t (env "d" * 2⁻¹)
      (mul_ne_zero hc'.2 (inv_ne_zero two_ne_zero))).congr fun v => by
        slope_values [rule30]
        exact congrArg Complex.sinh (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule30.heads]) rule30_cut (.inl rfl)
    fun E => rule30_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule30]))

/-- `(sinh(d/2 + e x/2)^2)^n` in place of `sinh(d/2 + e x/2)^(2 n)`: it has a value for both signs of `sinh`. -/
def rule30_bothSigns : CRule where
  id := "integration.rubi_6_7_7_r28_both_signs"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.pow (.pow (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2)) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2)) (.var "n"))))]
  independent := ["F", "c", "a", "b", "f", "g", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.var "f") (.var "g")) (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := []
  priority := 206824
  description := "RUBI 6.7.7 #28"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:28" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#28"

noncomputable def rule30_bothSigns.heads : List OSR.HeadSem := []

theorem rule30_bothSigns_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule30_bothSigns.conditions rule30_bothSigns.body F'
      [((.pow (.app1 .sinh (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2)),
        (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule30_bothSigns.conditions F' rule30_bothSigns.result rule30_bothSigns.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule30_bothSigns] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  obtain ⟨hg, hc⟩ := hc
  obtain rfl : g = -f := by linear_combination hg
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := pow_ne_zero_iff two_ne_zero |>.1 (L.pow.ne_zero _ _ hz)
  have h4 := L.alg.ne_zero _ _ hz
  have E0 := L.fn.exp_ne (d * 2⁻¹ + e * x * 2⁻¹)
  have e2 : I.exp (d + e * x) = I.exp (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rw [sq, ← L.fn.exp_add]
    congr 1
    ring
  have q := L.fn.hsq (d * 2⁻¹ + e * x * 2⁻¹)
  have c : I.fn .cosh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 + 1 := by
    rw [L.fn.cosh_exp, L.fn.sinh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  have s : I.fn .sinh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) := by
    rw [L.fn.sinh_exp, L.fn.sinh_exp, L.fn.cosh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  refine ⟨⟨hF1, L.sinh_defined _, hz⟩, ⟨⟨⟨hf, u0⟩, hF2⟩, ⟨L.sinh_defined _, w0⟩, hz⟩, ?_, ?_⟩
  · rw [c] at u0 ⊢
    rw [s]
    generalize I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) = C at *
    generalize I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) = S at *
    have f0 : f ≠ 0 := by
      rintro rfl
      exact u0 (by ring)
    rw [show f + -f * (2 * S ^ 2 + 1) = -2 * f * S ^ 2 by ring]
    field_simp
    ring
  · generalize P.pow (I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) n = X1 at *
    field_simp

theorem rule30_bothSigns_v2fractional_real : CRule.HoldsFX rule30_bothSigns.heads rule30_bothSigns .real := by
  refine ⟨by simp [Supported, rule30_bothSigns.heads], fun E _ => rule30_bothSigns_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule30_bothSigns] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  have u0 := L.pow.ne_zero _ _ hx.2.2
  refine .inl (sq_pos_of_ne_zero fun h => u0 ?_)
  have h1 : Real.sinh (d * 2⁻¹ + e * x * 2⁻¹) = 0 := h
  have h2 : d + e * x = 0 := by linear_combination 2 * Real.sinh_eq_zero.1 h1
  rw [h2]
  change f + g * Real.cosh 0 = 0
  rw [Real.cosh_zero]
  linear_combination hc.1

end OSR.Rubi.S6_7_7
