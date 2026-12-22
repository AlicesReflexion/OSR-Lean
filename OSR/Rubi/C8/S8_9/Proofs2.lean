module

public import OSR.Rubi.C8.S8_9.Lemmas
public import OSR.Rubi.C8.S8_9.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.9: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
product logarithm (`ProductLogCalc`); the statements over ℝ and over ℂ are its two instances. -/

namespace OSR.Rubi.S8_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {W : 𝕜 → 𝕜} {D : Set 𝕜}

/-- RUBI 8.9 #29, strengthened: `a ≠ 0` is appended. -/
def rule29_nondegenerate : CRule where
  id := "integration.rubi_8_9_r29_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))))) (.int (-1)))))]
  independent := ["m", "d", "a"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 208070
  description := "RUBI 8.9 #29"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:29" "8 Special functions/8.9 Product logarithm function.m#29"

/-- The heads `rule29_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule29_nondegenerate.heads : List OSR.HeadSem := rule29.heads

theorem rule29_nondegenerate_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) (neg : I.lt (-1) 0) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions
      rule29_nondegenerate.body rule29_nondegenerate.result
      rule29_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule29_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "d" = d, env "m" = m at *
  obtain ⟨hm, ha⟩ := hcs
  obtain ⟨hM, hD, hQ⟩ := hF
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hWx : ∀ᶠ x in 𝓝 t, ¬W (a * x) = 0 := by
    filter_upwards [hM, hD] with x h1 h2
    exact wc.ne_zero _ h2 (mul_ne_zero ha (K.ne_zero _ _ h1))
  have hW := hWx.self_of_nhds
  have ht := K.ne_zero _ _ hM.self_of_nhds
  have hm1 : m + 1 ≠ 0 := fun h =>
    oc.ne _ _ (oc.trans _ _ _ neg hm) (by linear_combination -h)
  have hR : ∀ᶠ x in 𝓝 t, ¬W (a * x) = 0 ∧ ¬d + d * W (a * x) = 0 ∨
      P.powDefined (W (a * x) * (d + d * W (a * x))) (-1) := by
    filter_upwards [hWx, hQ] with x h1 h2
    exact Or.inl ⟨h1, K.ne_of_closed_neg_one h2⟩
  have hR' : ∀ᶠ x in 𝓝 t, (¬d = 0 ∧ ¬m + 1 = 0) ∧ ¬W (a * x) = 0 ∨
      P.powDefined (d * (m + 1) * W (a * x)) (-1) := hWx.mono fun x h => Or.inl ⟨⟨hd, hm1⟩, h⟩
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hw := (wc.deriv _ hD.self_of_nhds hW).comp t ((hasDerivAt_id t).const_mul a)
  have H := (((K.hasDerivAt_var hM1.self_of_nhds).fun_mul (hw.fun_inv hW)).mul_const
    (d * (m + 1))⁻¹).fun_add (hΦ.const_mul (-(m * (m + 1)⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Function.comp, id, mul_inv]; ring)
  simp only [Function.comp, id]
  rw [K.pow_add_one m ht]
  generalize W (a * t) = w at *
  field_simp
  ring

theorem rule29_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule29_nondegenerate.heads rule29_nondegenerate .real :=
  ⟨supported_real, fun E hE => rule29_nondegenerate_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (ordCalc_realWith E)
    (by simp [Interp.withExt, Interp.real])⟩

theorem rule29_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule29_nondegenerate.heads rule29_nondegenerate .complex :=
  ⟨supported_complex, fun E hE => rule29_nondegenerate_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (ordCalc_complexWith E)
    (by simp [Interp.withExt, Interp.complex])⟩

theorem rule29_fails [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D) (ho : I.lt 0 1)
    (hz : 0 ∈ D)
    (hW : W 0 = 0) : ¬ AntiderivRecHoldsF I P "x" rule29.conditions
      rule29.body rule29.result rule29.integrals := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k := K.int_defined
  have h0 : P.powDefined 1 0 := by simpa using hi 1 0 one_ne_zero
  have h1 : P.powDefined 1 1 := by simpa using hi 1 1 one_ne_zero
  have h1' : P.powDefined 1 (-1) := by simpa using hi 1 (-1) one_ne_zero
  have h2' : P.powDefined 1 (-2) := by simpa using hi 1 (-2) one_ne_zero
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivRecHoldsF_result
    (fun s => if s = "a" then 0 else 1) 1 ?_ ?_ (fun Φ => ?_)
  · simp [rule29, CondF, DefinedF, evalF, ho]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv0 : P.powDefined v 0 := by simpa using hi v 0 hv
    have hv1 : P.powDefined v 1 := by simpa using hi v 1 hv
    have hv2 : P.powDefined v (-1) := by simpa using hi v (-1) hv
    have hv3 : P.pow v 0 = 1 := by simpa using K.pow_int v 0
    simp [rule29, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hz, hW, h0,
      h1, h1', h2', one_add_one_eq_two, hv, hv0, hv1, hv2, hv3]
  · simp [rule29, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom, hz, hW,
      h0, h1, h1', h2', h3]

/-- 8.9 #29 fails over `ℝ` at `a = 0` and `d = m = 1`: the integrand is `x`, and the result divides by
`W(0) = 0`. -/
theorem rule29_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule29.heads rule29 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule29.heads hsup
  exact rule29_fails (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (by simp [Interp.withExt, Interp.real]) zero_mem_real
    realProductLog_zero (h E hE)

/-- 8.9 #29 fails over `ℂ` at `a = 0` and `d = m = 1`: the integrand is `x`, and the result divides by
`W(0) = 0`. -/
theorem rule29_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule29.heads rule29 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule29.heads hsup
  exact rule29_fails (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (by simp [Interp.withExt, Interp.complex]) zero_mem_complex
    complexProductLog_zero (h E hE)

theorem rule31_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule31.conditions
      rule31.body rule31.result
      rule31.integrals := by
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "d" = d, env "m" = m at *
  rename' hcs => hm
  obtain ⟨hM, hD, hQ⟩ := hF
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => oc.ne _ _ hm (by linear_combination h)
  have ht := K.ne_zero _ _ hM.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((K.hasDerivAt_var hM1.self_of_nhds).mul_const (d * (m + 1))⁻¹).fun_add hΦ.fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one m ht]
  generalize W (a * t) = w at *
  field_simp
  ring

theorem rule31_v2fractional_real :
    CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨supported_real, fun E hE => rule31_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (ordCalc_realWith E)⟩

theorem rule31_v2fractional_complex :
    CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨supported_complex, fun E hE => rule31_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (ordCalc_complexWith E)⟩

/-- RUBI 8.9 #35, strengthened: `n p ≠ 0` is appended. -/
def rule35_nondegenerate : CRule where
  id := "integration.rubi_8_9_r35_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:35"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "p")) (.int (-1))))
  independent := ["c", "a", "n", "p", "d"]
  conditions := [.ne (.app2 .mul (.var "n") (.var "p")) (.int 0)]
  priority := 208076
  description := "RUBI 8.9 #35"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:35" "8 Special functions/8.9 Product logarithm function.m#35"

/-- The heads `rule35_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule35_nondegenerate.heads : List OSR.HeadSem := rule35.heads

theorem rule35_nondegenerate_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivHoldsUnderF I P "x" rule35_nondegenerate.conditions
      rule35_nondegenerate.body rule35_nondegenerate.result := by
  intro env hcs t hF
  simp [rule35_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨hn, hp⟩ := hcs
  obtain ⟨⟨⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW : d + d * W (a * P.pow t n) ≠ 0 :=
    hQ.self_of_nhds.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have ht := K.ne_zero _ _ hN.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (wc.hasDerivAt_pow_monomial K hN.self_of_nhds hD.self_of_nhds
    hP.self_of_nhds).mul_const (d * n * p)⁻¹
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp

theorem rule35_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule35_nondegenerate.heads rule35_nondegenerate .real :=
  ⟨supported_real, fun E hE => rule35_nondegenerate_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule35_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule35_nondegenerate.heads rule35_nondegenerate .complex :=
  ⟨supported_complex, fun E hE => rule35_nondegenerate_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule35_fails [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D)
    {z : 𝕜} (hz : z ∈ D)
    (hW : W z = 1) : ¬ AntiderivHoldsUnderF I P "x" rule35.conditions
      rule35.body rule35.result := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k := K.int_defined
  have h0 : P.powDefined 1 0 := by simpa using hi 1 0 one_ne_zero
  have h1 : P.powDefined 1 1 := by simpa using hi 1 1 one_ne_zero
  have h1' : P.powDefined 1 (-1) := by simpa using hi 1 (-1) one_ne_zero
  have h2' : P.powDefined 1 (-2) := by simpa using hi 1 (-2) one_ne_zero
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivHoldsUnderF_result
    (fun s => if s = "a" then z else if s = "n" then 0 else 1) 1 ?_ ?_ ?_
  · simp [rule35, CondF, DefinedF, evalF]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv0 : P.powDefined v 0 := by simpa using hi v 0 hv
    have hv1 : P.powDefined v 1 := by simpa using hi v 1 hv
    have hv2 : P.powDefined v (-1) := by simpa using hi v (-1) hv
    have hv3 : P.pow v 0 = 1 := by simpa using K.pow_int v 0
    simp [rule35, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hz, hW, h0,
      h1, h1', h2', one_add_one_eq_two, hv, hv0, hv1, hv2, hv3]
  · simp [rule35, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom, hz, hW,
      h0, h1, h1', h2', h3]

/-- 8.9 #35 fails over `ℝ` at `a = e`, `n = 0`, and `c = d = p = 1`: the integrand is defined near `x = 1`,
and the result divides by `n`. -/
theorem rule35_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule35.heads rule35 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule35.heads hsup
  exact rule35_fails (PowerCalc.realWith E) (ProductLogCalc.real hE) exp_one_mem_real
    realProductLog_exp_one (h E hE)

/-- 8.9 #35 fails over `ℂ` at `a = e`, `n = 0`, and `c = d = p = 1`: the integrand is defined near `x = 1`,
and the result divides by `n`. -/
theorem rule35_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule35.heads rule35 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule35.heads hsup
  exact rule35_fails (PowerCalc.complexWith E) (ProductLogCalc.complex hE) exp_one_mem_complex
    complexProductLog_exp_one (h E hE)

theorem rule36_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivHoldsUnderF I P "x" rule36.conditions
      rule36.body rule36.result := by
  intro env hcs t hF
  simp [rule36, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hm, hmn⟩ := hcs
  obtain ⟨⟨hM, ⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  refine ⟨by tauto, ?_⟩
  have H := (wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP1.self_of_nhds).mul_const (c * (d * (m + 1))⁻¹)
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [show (p + -1) * n = -(m + 1) by linear_combination hmn, K.pow_add_neg_one p hcW]
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rule36_v2fractional_real :
    CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨supported_real, fun E hE => rule36_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule36_v2fractional_complex :
    CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨supported_complex, fun E hE => rule36_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule40_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule40.conditions
      rule40.body rule40.result
      rule40.integrals := by
  intro env hcs t hF
  simp [rule40, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hm, -⟩ := hcs
  obtain ⟨⟨hM, ⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP1.self_of_nhds).mul_const (c * (d * (m + 1))⁻¹)).fun_add
    (hΦ.const_mul (-(c * (m + n * (p + -1) + 1) * (m + 1)⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_neg_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rule40_v2fractional_real :
    CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨supported_real, fun E hE => rule40_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule40_v2fractional_complex :
    CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨supported_complex, fun E hE => rule40_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule41_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule41.conditions
      rule41.body rule41.result
      rule41.integrals := by
  intro env hcs t hF
  simp [rule41, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, hn, hlt⟩ := hcs
  obtain ⟨⟨hM, ⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + n * p + 1 ≠ 0 := by
    replace hn := K.ne_of_closed_neg_one hn
    intro h
    refine oc.ne _ _ hlt ?_
    field_simp
    linear_combination h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP.self_of_nhds).mul_const (d * (m + n * p + 1))⁻¹).fun_add
    (hΦ.const_mul (-(m + 1) * (c * (m + n * p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  generalize hs : m + n * p + 1 = s at *
  field_simp
  subst hs
  ring

theorem rule41_v2fractional_real :
    CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨supported_real, fun E hE => rule41_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (ordCalc_realWith E)⟩

theorem rule41_v2fractional_complex :
    CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨supported_complex, fun E hE => rule41_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (ordCalc_complexWith E)⟩

end

end OSR.Rubi.S8_9
