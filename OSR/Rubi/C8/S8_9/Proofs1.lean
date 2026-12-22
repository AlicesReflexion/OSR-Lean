module

public import OSR.Rubi.C8.S8_9.Lemmas
public import OSR.Rubi.C8.S8_9.Stated
public import OSR.Toolkit.ErrorFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReciprocalSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.9: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
product logarithm (`ProductLogCalc`); the statements over ℝ and over ℂ are its two instances. -/

namespace OSR.Rubi.S8_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {W : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule1_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hp, -, hb⟩ := hcs
  obtain ⟨hD, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hp1 : p + 1 ≠ 0 := fun h => oc.ne _ _ hp (by linear_combination h)
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a + b * x) = 0 ∨ P.powDefined (1 + W (a + b * x)) (-1))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_affine_mul_pow K hD.self_of_nhds hP.self_of_nhds).mul_const (b * (p + 1))⁻¹).fun_add
    (hΦ.const_mul (p * (c * (p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a + b * t) = w at *
  field_simp
  ring

theorem rule1_v2fractional_real :
    CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨supported_real, fun E hE => rule1_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (ordCalc_realWith E)⟩

theorem rule1_v2fractional_complex :
    CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨supported_complex, fun E hE => rule1_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (ordCalc_complexWith E)⟩

theorem rule2_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨-, -, hb, -⟩ := hcs
  obtain ⟨hD, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a + b * x) = 0 ∨ P.powDefined (1 + W (a + b * x)) (-1))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_affine_mul_pow K hD.self_of_nhds hP.self_of_nhds).mul_const b⁻¹).fun_add (hΦ.const_mul (-p))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  
  generalize P.pow _ p = q at *
  generalize W (a + b * t) = w at *
  field_simp
  ring

theorem rule2_v2fractional_real :
    CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨supported_real, fun E hE => rule2_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule2_v2fractional_complex :
    CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨supported_complex, fun E hE => rule2_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule4_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule4.conditions
      rule4.body rule4.result
      rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨hN, hD⟩, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a * P.pow x n) = 0 ∨ P.powDefined (1 + W (a * P.pow x n)) (-1))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (wc.hasDerivAt_mul_pow_monomial K hN.self_of_nhds hD.self_of_nhds hP.self_of_nhds).fun_add (hΦ.const_mul (-(n * p)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rule4_v2fractional_real :
    CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨supported_real, fun E hE => rule4_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule4_v2fractional_complex :
    CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨supported_complex, fun E hE => rule4_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule5_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨hN, hD⟩, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a * P.pow x n) = 0 ∨ P.powDefined (1 + W (a * P.pow x n)) (-1))
  have hnp : n * p + 1 ≠ 0 := by
    intro h
    have hn : n ≠ 0 := by rintro rfl; simp at h
    rcases hcs.2.2.2 with h' | ⟨h2, h'⟩
    · exact hn (by linear_combination h' - h)
    · exact mul_ne_zero hn (inv_ne_zero (K.ne_of_closed_neg_one h2)) (by linear_combination h' - h)
  clear hcs
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_mul_pow_monomial K hN.self_of_nhds hD.self_of_nhds hP.self_of_nhds).mul_const (n * p + 1)⁻¹).fun_add
    (hΦ.const_mul (n * p * (c * (n * p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  generalize hs : n * p + 1 = s at *
  field_simp
  subst hs
  ring

theorem rule5_v2fractional_real :
    CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨supported_real, fun E hE => rule5_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule5_v2fractional_complex :
    CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨supported_complex, fun E hE => rule5_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule7_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule7.conditions
      rule7.body rule7.result
      rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hm, -⟩ := hcs
  obtain ⟨hM, ⟨hN, hD⟩, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a * P.pow x n) = 0 ∨ P.powDefined (1 + W (a * P.pow x n)) (-1))
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP.self_of_nhds).mul_const (m + 1)⁻¹).fun_add
    (hΦ.const_mul (-(n * p * (m + 1)⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rule7_v2fractional_real :
    CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨supported_real, fun E hE => rule7_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule7_v2fractional_complex :
    CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨supported_complex, fun E hE => rule7_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule8_holdsF [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule8.conditions
      rule8.body rule8.result
      rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hM, ⟨hN, hD⟩, hP⟩ := hF
  have hm1 : m + n * p + 1 ≠ 0 := by
    intro h
    obtain ⟨-, -, -, -, -, h6, -, -, -, -, -, -, hn0, hp0⟩ := hcs
    have hk : p + (m + 1) * n⁻¹ = 0 := by field_simp; linear_combination h
    rw [hk] at h6
    rcases h6 with (h1 | ⟨-, j, hj⟩) | ⟨-, hlt⟩
    · exact mul_ne_zero hn0 hp0 (by linear_combination h - h1)
    · have h2 : (0 : 𝕜) + -2⁻¹ = j := (I.toInt?_eq _ _).1 hj
      have h3 : (2 * j : 𝕜) = -1 := by rw [← h2]; simp
      have h4 : 2 * j = -1 := by exact_mod_cast h3
      omega
    · exact oc.ne _ _ hlt rfl
  clear hcs
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a * P.pow x n) = 0 ∨ P.powDefined (1 + W (a * P.pow x n)) (-1))
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP.self_of_nhds).mul_const (m + n * p + 1)⁻¹).fun_add
    (hΦ.const_mul (n * p * (c * (m + n * p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  generalize hs : m + n * p + 1 = s at *
  field_simp
  subst hs
  ring

theorem rule8_v2fractional_real :
    CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨supported_real, fun E hE => rule8_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE) (ordCalc_realWith E)⟩

theorem rule8_v2fractional_complex :
    CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨supported_complex, fun E hE => rule8_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE) (ordCalc_complexWith E)⟩

theorem rule9_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule9.conditions
      rule9.body rule9.result
      rule9.integrals := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m at *
  obtain ⟨hM, hD, hf, hP⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hE := hD.mono fun x hx => (Or.inl (wc.one_add_ne _ hx) :
    ¬1 + W (a * x) = 0 ∨ P.powDefined (1 + W (a * x)) (-1))
  refine ⟨by tauto, fun Φ hΦ hΨ => ⟨Or.inl hc, ?_⟩⟩
  refine (hΦ.fun_add (hΨ.const_mul c⁻¹)).congr_deriv ?_
  rw [K.pow_add_one _ hcW]
  generalize W (a * t) = w at *
  field_simp

theorem rule9_v2fractional_real :
    CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨supported_real, fun E hE => rule9_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule9_v2fractional_complex :
    CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨supported_complex, fun E hE => rule9_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

/-- RUBI 8.9 #11, corrected: the result is `e^{W(a+b x)}/(b d)`, which equals RUBI's `(a+b x)/(b d W(a+b x))`
where `W(a+b x) ≠ 0`; and `b ≠ 0` is appended. -/
def rule11_corrected : CRule where
  id := "integration.rubi_8_9_r11_corrected"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .mul (.app1 .exp (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1))))
  independent := ["d", "a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208052
  description := "RUBI 8.9 #11"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:11" "8 Special functions/8.9 Product logarithm function.m#11"

/-- The heads `rule11_corrected` uses, with their registered meanings. -/
noncomputable def rule11_corrected.heads : List OSR.HeadSem := rule11.heads

/-- `hexp` and `hW` are the derivatives of the exponential and of the product logarithm. -/
theorem rule11_corrected_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D)
    (hexp : ∀ u, HasDerivAt I.exp (I.exp u) u ∧ I.exp u ≠ 0)
    (hW : ∀ z ∈ D, HasDerivAt W (1 / (I.exp (W z) * (1 + W z))) z) :
    AntiderivHoldsUnderF I P "x" rule11_corrected.conditions
      rule11_corrected.body
      rule11_corrected.result := by
  intro env hcs t hF
  simp [rule11_corrected, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hD, hQ⟩ := hF
  have hq := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hq (by rw [h]; ring)
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have he := (hexp (W (a + b * t))).2
  refine ⟨by tauto, ?_⟩
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have H := (chain (f := fun v => W (a + b * v)) (hexp _).1
    (chain (f := fun v => a + b * v) (hW _ hD.self_of_nhds) hf)).mul_const (d⁻¹ * b⁻¹)
  refine H.congr_deriv ?_
  rw [show d + d * W (a + b * t) = d * (1 + W (a + b * t)) by ring]
  field_simp

theorem rule11_corrected_v2fractional_real :
    CRule.HoldsFX rule11_corrected.heads rule11_corrected .real :=
  ⟨supported_real, fun E hE => rule11_corrected_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (fun u => ⟨Real.hasDerivAt_exp u, (Real.exp_pos u).ne'⟩)
    (fun _ hz => Heads.hasDerivAt_realProductLog hz)⟩

theorem rule11_corrected_v2fractional_complex :
    CRule.HoldsFX rule11_corrected.heads rule11_corrected .complex :=
  ⟨supported_complex, fun E hE => rule11_corrected_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (fun u => ⟨Complex.hasDerivAt_exp u, Complex.exp_ne_zero u⟩)
    (fun _ hz => Heads.hasDerivAt_complexProductLog hz)⟩

theorem rule11_fails (K : PowerCalc I P) (wc : ProductLogCalc I W D) (h0 : D ∈ 𝓝 0)
    (hW : W 0 = 0) : ¬ AntiderivHoldsUnderF I P "x" rule11.conditions
      rule11.body rule11.result := by
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivHoldsUnderF_result (fun s => if s = "a" then 0 else 1) 0 ?_ ?_ ?_
  · simp [rule11, CondF, DefinedF, evalF]
  · filter_upwards [h0] with v hv
    simp [rule11, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hv, wc.one_add_ne v hv]
  · simp [rule11, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hW, h3]

/-- 8.9 #11 fails over `ℝ` at `a = 0`, `b = d = 1`, at `x = 0`: the integrand
`1/(1 + W(x))` is defined there, and the result `x/W(x)` is `0/0`. -/
theorem rule11_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule11.heads rule11 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule11.heads hsup
  exact rule11_fails (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (Ioi_mem_nhds (neg_lt_zero.2 (Real.exp_pos (-1)))) realProductLog_zero (h E hE)

/-- 8.9 #11 fails over `ℂ` at `a = 0`, `b = d = 1`, at `x = 0`: the integrand
`1/(1 + W(x))` is defined there, and the result `x/W(x)` is `0/0`. -/
theorem rule11_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule11.heads rule11 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule11.heads hsup
  exact rule11_fails (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (((isOpen_lt continuous_const Complex.continuous_re).union
      (isOpen_ne_fun Complex.continuous_im continuous_const)).mem_nhds zero_mem_complex) complexProductLog_zero (h E hE)

/-- RUBI 8.9 #12, corrected: the first term is `x / d`; RUBI has `d x`. -/
def rule12_corrected : CRule where
  id := "integration.rubi_8_9_r12_corrected"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1)))))]
  independent := ["a", "b", "d"]
  priority := 208053
  description := "RUBI 8.9 #12"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:12" "8 Special functions/8.9 Product logarithm function.m#12"

/-- The heads `rule12_corrected` uses, with their registered meanings. -/
noncomputable def rule12_corrected.heads : List OSR.HeadSem := rule12.heads

theorem rule12_corrected_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule12_corrected.conditions
      rule12_corrected.body rule12_corrected.result
      rule12_corrected.integrals := by
  intro env hcs t hF
  simp [rule12_corrected, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hD, hQ⟩ := hF
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  refine ⟨by tauto, fun Φ hΦ => ⟨Or.inl hd, ?_⟩⟩
  refine (((hasDerivAt_id' t).mul_const d⁻¹).fun_add hΦ.fun_neg).congr_deriv ?_
  generalize W (a + b * t) = w at *
  field_simp
  ring

theorem rule12_corrected_v2fractional_real :
    CRule.HoldsFX rule12_corrected.heads rule12_corrected .real :=
  ⟨supported_real, fun E hE => rule12_corrected_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule12_corrected_v2fractional_complex :
    CRule.HoldsFX rule12_corrected.heads rule12_corrected .complex :=
  ⟨supported_complex, fun E hE => rule12_corrected_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

/-- `W / (d + d W)` is `1 / d - 1 / (d + d W)`, so the first term of the result is `x / d`; with
`d x` the derivative of the result is `2 - 1/4` where the integrand is `1/4`. -/
theorem rule12_fails [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D)
    {z : 𝕜} (hz : D ∈ 𝓝 z)
    (hW : W z = 1) : ¬ AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body rule12.result
      rule12.integrals := by
  intro h
  have h4 : (2 : 𝕜) + 2 = 4 := by norm_num
  have hD : ∀ᶠ v in 𝓝 (0 : 𝕜), z + 2 * v ∈ D :=
    (by fun_prop : Continuous fun v : 𝕜 => z + 2 * v).continuousAt.eventually (by simpa using hz)
  have h := ((h (fun s => if s = "a" then z else 2) (by simp [rule12, CondF, DefinedF, evalF]) 0
    (hD.mono fun v hv => by
      have hv' : (2 : 𝕜) + 2 * W (z + 2 * v) ≠ 0 := by
        rw [show (2 : 𝕜) + 2 * W (z + 2 * v) = 2 * (1 + W (z + 2 * v)) by ring]
        exact mul_ne_zero two_ne_zero (wc.one_add_ne _ hv)
      simp [rule12, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hv, hv'])).2
    (fun _ v => v * 4⁻¹) (by
      simpa [rule12, evalF, evalArgsF, wc.head, hW, h4, K.pow_neg_one] using
        (hasDerivAt_id (0 : 𝕜)).mul_const (4⁻¹ : 𝕜))).2
  simp [rule12, evalF, evalArgsF, recEnv, wc.head, hW, h4, K.pow_neg_one] at h
  have h' : HasDerivAt (fun v : 𝕜 => 2 * v + -(v * 4⁻¹)) (2 * 1 + -(1 * 4⁻¹)) 0 :=
    ((hasDerivAt_id' (0 : 𝕜)).const_mul 2).fun_add ((hasDerivAt_id' (0 : 𝕜)).mul_const _).fun_neg
  have := h.unique h'
  norm_num at this

/-- 8.9 #12 fails over `ℝ` at `a = e` and `b = d = 2`, at `x = 0`: the integrand is `1/4` there,
and the derivative of the result is `2 - 1/4`.  RUBI's first term `d x` should be `x / d`. -/
theorem rule12_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule12.heads rule12 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule12.heads hsup
  exact rule12_fails (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (Ioi_mem_nhds exp_one_mem_real)
    realProductLog_exp_one (h E hE)

/-- 8.9 #12 fails over `ℂ` at `a = e` and `b = d = 2`, at `x = 0`: the integrand is `1/4` there,
and the derivative of the result is `2 - 1/4`.  RUBI's first term `d x` should be `x / d`. -/
theorem rule12_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule12.heads rule12 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule12.heads hsup
  exact rule12_fails (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (((isOpen_lt continuous_const Complex.continuous_re).union
      (isOpen_ne_fun Complex.continuous_im continuous_const)).mem_nhds exp_one_mem_complex)
    complexProductLog_exp_one (h E hE)

theorem rule13_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result
      rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨-, -, hb, -⟩ := hcs
  obtain ⟨⟨hD, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_affine_mul_pow K hD.self_of_nhds hP1.self_of_nhds).mul_const (c * (b * d)⁻¹)).fun_add (hΦ.const_mul (-(c * p)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_neg_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a + b * t) = w at *
  field_simp
  ring

theorem rule13_v2fractional_real :
    CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨supported_real, fun E hE => rule13_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule13_v2fractional_complex :
    CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨supported_complex, fun E hE => rule13_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule15_holdsF [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D) (rc : RootCalc I)
    {erf erfi : 𝕜 → 𝕜} (ec : ErfCalc I erf erfi)
    (hE : ∀ z, I.ext.head ⟨"rubi1", "Erfi"⟩ [z] = erfi z ∧ I.ext.headDefined ⟨"rubi1", "Erfi"⟩ [z]) :
    AntiderivHoldsUnderF I P "x" rule15.conditions
      rule15.body
      rule15.result := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom,
    K.pow_neg_one, (hE _).1, (hE _).2] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc0, hb, -⟩ := hcs
  obtain ⟨⟨⟨hD, hR⟩, -⟩, hQ⟩ := hF
  obtain ⟨hcr, hcs⟩ := rc.pos _ hc0
  obtain ⟨hpr, hps⟩ := rc.pi_mul _ hc0
  have hc2 := rc.sq _ hcr
  have hrd : I.root (c * W (a + b * t)) 2 * (d + d * W (a + b * t)) ≠ 0 :=
    hQ.self_of_nhds.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hr := left_ne_zero_of_mul hrd
  have hd : d ≠ 0 := fun h => right_ne_zero_of_mul hrd (by rw [h]; ring)
  have hr2 := rc.sq _ hR.self_of_nhds
  have hcW : c * W (a + b * t) ≠ 0 := by rw [← hr2]; exact pow_ne_zero 2 hr
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hW
  have hexp := wc.mul_exp _ hD.self_of_nhds
  have hq := rc.pi_ne
  refine ⟨by tauto, ?_⟩
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hw := chain (f := fun v => a + b * v) (wc.deriv _ hD.self_of_nhds hW) hf
  have hu := (chain (F := fun u => I.root u 2) (f := fun v => c * W (a + b * v))
    (rc.deriv _ hR.self_of_nhds hcW) (hw.const_mul c)).mul_const (I.root (c) 2)⁻¹
  have H := ((chain (f := fun v => I.root (c * W (a + b * v)) 2 * (I.root (c) 2)⁻¹)
    (ec.erfi_deriv _) hu).const_mul (I.root I.pi 2 * I.root (c) 2)).mul_const (b * c * d)⁻¹
  rw [hps]
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  have harg : (I.root (c * W (a + b * t)) 2 * (I.root (c) 2)⁻¹) ^ 2 = W (a + b * t) := by
    rw [mul_pow, hr2, inv_pow, hc2]
    field_simp
  rw [harg]
  generalize I.exp (W (a + b * t)) = e at *
  generalize I.root (c * W (a + b * t)) 2 = r at *
  generalize I.root (c) 2 = s at *
  generalize I.root I.pi 2 = q at *
  generalize W (a + b * t) = w at *
  have hA : a + b * t = w * e := hexp.symm
  rw [hA] at hz ⊢
  have he := right_ne_zero_of_mul hz
  field_simp

theorem rule15_supported_real : Supported HeadSem.real rule15.heads := by
  simp [Supported, rule15.heads, rule15.heads, Heads.erfi, Heads.productLog]

theorem rule15_supported_complex : Supported HeadSem.complex rule15.heads := by
  simp [Supported, rule15.heads, rule15.heads, Heads.erfi, Heads.productLog]

theorem rule15_v2fractional_real :
    CRule.HoldsFX rule15.heads rule15 .real := by
  refine ⟨rule15_supported_real, fun E hE => ?_⟩
  have h := hE Heads.erfi (by simp [rule15.heads, rule15.heads]) _ rfl
  simp only [Ext.Gives, Heads.erfi] at h
  exact rule15_holdsF (PowerCalc.realWith E)
    (ProductLogCalc.real fun g hg => hE g (by simp_all [rule15.heads, rule15.heads]))
    (RootCalc.real E) (ErfCalc.real E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

theorem rule15_v2fractional_complex :
    CRule.HoldsFX rule15.heads rule15 .complex := by
  refine ⟨rule15_supported_complex, fun E hE => ?_⟩
  have h := hE Heads.erfi (by simp [rule15.heads, rule15.heads]) _ rfl
  simp only [Ext.Gives, Heads.erfi] at h
  exact rule15_holdsF (PowerCalc.complexWith E)
    (ProductLogCalc.complex fun g hg => hE g (by simp_all [rule15.heads, rule15.heads]))
    (RootCalc.complex E) (ErfCalc.complex E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

theorem rule16_holdsF [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D) (rc : RootCalc I)
    {erf erfi : 𝕜 → 𝕜} (ec : ErfCalc I erf erfi)
    (hE : ∀ z, I.ext.head ⟨"rubi1", "Erf"⟩ [z] = erf z ∧ I.ext.headDefined ⟨"rubi1", "Erf"⟩ [z]) :
    AntiderivHoldsUnderF I P "x" rule16.conditions
      rule16.body
      rule16.result := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom,
    K.pow_neg_one, (hE _).1, (hE _).2] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc0, hb, -⟩ := hcs
  obtain ⟨⟨⟨hD, hR⟩, -⟩, hQ⟩ := hF
  replace hc0 := rc.neg_pos _ hc0
  obtain ⟨hcr, hcs⟩ := rc.pos _ hc0
  obtain ⟨hpr, hps⟩ := rc.pi_mul _ hc0
  rw [mul_neg] at hpr hps
  have hc2 := rc.sq _ hcr
  have hrd : I.root (c * W (a + b * t)) 2 * (d + d * W (a + b * t)) ≠ 0 :=
    hQ.self_of_nhds.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hr := left_ne_zero_of_mul hrd
  have hd : d ≠ 0 := fun h => right_ne_zero_of_mul hrd (by rw [h]; ring)
  have hr2 := rc.sq _ hR.self_of_nhds
  have hcW : c * W (a + b * t) ≠ 0 := by rw [← hr2]; exact pow_ne_zero 2 hr
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hW
  have hexp := wc.mul_exp _ hD.self_of_nhds
  have hq := rc.pi_ne
  refine ⟨by tauto, ?_⟩
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hw := chain (f := fun v => a + b * v) (wc.deriv _ hD.self_of_nhds hW) hf
  have hu := (chain (F := fun u => I.root u 2) (f := fun v => c * W (a + b * v))
    (rc.deriv _ hR.self_of_nhds hcW) (hw.const_mul c)).mul_const (I.root (-c) 2)⁻¹
  have H := ((chain (f := fun v => I.root (c * W (a + b * v)) 2 * (I.root (-c) 2)⁻¹)
    (ec.erf_deriv _) hu).const_mul (I.root I.pi 2 * I.root (-c) 2)).mul_const (b * c * d)⁻¹
  rw [hps]
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  have harg : -(I.root (c * W (a + b * t)) 2 * (I.root (-c) 2)⁻¹) ^ 2 = W (a + b * t) := by
    rw [mul_pow, hr2, inv_pow, hc2]
    field_simp
  rw [harg]
  generalize I.exp (W (a + b * t)) = e at *
  generalize I.root (c * W (a + b * t)) 2 = r at *
  generalize I.root (-c) 2 = s at *
  generalize I.root I.pi 2 = q at *
  generalize W (a + b * t) = w at *
  have hA : a + b * t = w * e := hexp.symm
  rw [hA] at hz ⊢
  have he := right_ne_zero_of_mul hz
  field_simp

theorem rule16_supported_real : Supported HeadSem.real rule16.heads := by
  simp [Supported, rule16.heads, rule16.heads, Heads.erf, Heads.productLog]

theorem rule16_supported_complex : Supported HeadSem.complex rule16.heads := by
  simp [Supported, rule16.heads, rule16.heads, Heads.erf, Heads.productLog]

theorem rule16_v2fractional_real :
    CRule.HoldsFX rule16.heads rule16 .real := by
  refine ⟨rule16_supported_real, fun E hE => ?_⟩
  have h := hE Heads.erf (by simp [rule16.heads, rule16.heads]) _ rfl
  simp only [Ext.Gives, Heads.erf] at h
  exact rule16_holdsF (PowerCalc.realWith E)
    (ProductLogCalc.real fun g hg => hE g (by simp_all [rule16.heads, rule16.heads]))
    (RootCalc.real E) (ErfCalc.real E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

theorem rule16_v2fractional_complex :
    CRule.HoldsFX rule16.heads rule16 .complex := by
  refine ⟨rule16_supported_complex, fun E hE => ?_⟩
  have h := hE Heads.erf (by simp [rule16.heads, rule16.heads]) _ rfl
  simp only [Ext.Gives, Heads.erf] at h
  exact rule16_holdsF (PowerCalc.complexWith E)
    (ProductLogCalc.complex fun g hg => hE g (by simp_all [rule16.heads, rule16.heads]))
    (RootCalc.complex E) (ErfCalc.complex E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

theorem rule17_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body rule17.result
      rule17.integrals := by
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨hp, -, hb, -⟩ := hcs
  obtain ⟨⟨hD, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hp1 : p + 1 ≠ 0 := fun h => oc.ne _ _ hp (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_affine_mul_pow K hD.self_of_nhds hP.self_of_nhds).mul_const (b * d * (p + 1))⁻¹).fun_add
    (hΦ.const_mul (-(c * (p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a + b * t) = w at *
  field_simp
  ring

theorem rule17_v2fractional_real :
    CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨supported_real, fun E hE => rule17_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (ordCalc_realWith E)⟩

theorem rule17_v2fractional_complex :
    CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨supported_complex, fun E hE => rule17_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (ordCalc_complexWith E)⟩

theorem rule22_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivHoldsUnderF I P "x" rule22.conditions
      rule22.body rule22.result := by
  intro env hcs t hF
  simp [rule22, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨hnp, -⟩ := hcs
  obtain ⟨⟨⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, ?_⟩
  have H := (wc.hasDerivAt_mul_pow_monomial K hN.self_of_nhds hD.self_of_nhds hP1.self_of_nhds).mul_const (c * d⁻¹)
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [mul_comm (p + -1) n, hnp, K.pow_add_neg_one p hcW]
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rule22_v2fractional_real :
    CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨supported_real, fun E hE => rule22_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule22_v2fractional_complex :
    CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨supported_complex, fun E hE => rule22_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule26_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule26.conditions
      rule26.body rule26.result
      rule26.integrals := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_mul_pow_monomial K hN.self_of_nhds hD.self_of_nhds hP1.self_of_nhds).mul_const (c * d⁻¹)).fun_add
    (hΦ.const_mul (-(c * (n * (p + -1) + 1))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rule26_v2fractional_real :
    CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨supported_real, fun E hE => rule26_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule26_v2fractional_complex :
    CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨supported_complex, fun E hE => rule26_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule27_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule27.conditions
      rule27.body rule27.result
      rule27.integrals := by
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨-, hnp, -⟩ := hcs
  obtain ⟨⟨⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  replace hnp := oc.ne _ _ hnp
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_mul_pow_monomial K hN.self_of_nhds hD.self_of_nhds hP.self_of_nhds).mul_const (d * (n * p + 1))⁻¹).fun_add
    (hΦ.const_mul (-(c * (n * p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  generalize hs : n * p + 1 = s at *
  field_simp
  subst hs
  ring

theorem rule27_v2fractional_real :
    CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨supported_real, fun E hE => rule27_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (ordCalc_realWith E)⟩

theorem rule27_v2fractional_complex :
    CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨supported_complex, fun E hE => rule27_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (ordCalc_complexWith E)⟩

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule6_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerInv P) :
    AntiderivSubstHoldsF I P rule6.x rule6.conditions rule6.body rule6.result
      rule6.integrals rule6.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .inv_two K hv (.pow
    (.app2 _ (.var rfl) (.head _ (.cons (.app2 _ (.var rfl) (.inv_pow R)) .nil))) (.var rfl) (by
    decide))⟩

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.productLog], fun E _ =>
    rule6_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E) (PowerInv.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.productLog], fun E _ =>
    rule6_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E) (PowerInv.complexWith E)⟩

theorem rule10_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerInv P) :
    AntiderivSubstHoldsF I P rule10.x rule10.conditions rule10.body rule10.result
      rule10.integrals rule10.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .swap' (.inv_pow K A
    R hv) (.pow (.app2 _ (.var rfl) (.head _ (.cons (.app2 _ (.var rfl) (.inv_pow R)) .nil))) (.var
    rfl) (by decide))⟩

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads, Heads.productLog], fun E _ =>
    rule10_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E) (PowerInv.realWith E)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.productLog], fun E _ =>
    rule10_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E) (PowerInv.complexWith E)⟩

theorem rule21_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerInv P) :
    AntiderivSubstHoldsF I P rule21.x rule21.conditions rule21.body rule21.result
      rule21.integrals rule21.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .mul_left (.int _)
    (.inv_two_mul K hv (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.head _ (.cons (.app2 _ (.var rfl)
    (.inv_pow R)) .nil)))))⟩

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads, Heads.productLog], fun E _ =>
    rule21_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E) (PowerInv.realWith E)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads, Heads.productLog], fun E _ =>
    rule21_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E) (PowerInv.complexWith E)⟩

theorem rule28_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerInv P) :
    AntiderivSubstHoldsF I P rule28.x rule28.conditions rule28.body rule28.result
      rule28.integrals rule28.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .mul_left (.pow
    (.app2 _ (.var rfl) (.head _ (.cons (.app2 _ (.var rfl) (.inv_pow R)) .nil))) (.var rfl) (by
    decide)) (.inv_two_mul K hv (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.head _ (.cons (.app2 _
    (.var rfl) (.inv_pow R)) .nil)))))⟩

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads, Heads.productLog], fun E _ =>
    rule28_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E) (PowerInv.realWith E)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads, Heads.productLog], fun E _ =>
    rule28_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E) (PowerInv.complexWith E)⟩

end

end OSR.Rubi.S8_9
