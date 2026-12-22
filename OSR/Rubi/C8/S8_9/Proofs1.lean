module

public import OSR.Rubi.C8.S8_9.Lemmas
public import OSR.Rubi.C8.S8_9.Stated
public import OSR.Toolkit.ErrorFunctions
public import OSR.Toolkit.MathlibImports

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

/-- RUBI 8.9 #1, strengthened: `b ≠ 0` is appended. -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_8_9_r1_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "p") (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.int 1) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int (-1)))))]
  independent := ["c", "a", "b", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "b") (.int 0)]
  priority := 208042
  description := "RUBI 8.9 #1"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:1" "8 Special functions/8.9 Product logarithm function.m#1"

/-- The heads `rule1_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule1_nondegenerate.heads : List OSR.HeadSem := rule1.heads

theorem rule1_nondegenerate_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body rule1_nondegenerate.result
      rule1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hp, hb⟩ := hcs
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

theorem rule1_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule1_nondegenerate.heads rule1_nondegenerate .real :=
  ⟨supported_real, fun E hE => rule1_nondegenerate_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (ordCalc_realWith E)⟩

theorem rule1_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule1_nondegenerate.heads rule1_nondegenerate .complex :=
  ⟨supported_complex, fun E hE => rule1_nondegenerate_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (ordCalc_complexWith E)⟩

theorem rule1_fails [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D) (ho : I.lt (-2) (-1))
    {z : 𝕜} (hz : z ∈ D)
    (hW : W z = 1) : ¬ AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result rule1.integrals := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k := K.int_defined
  have h0 : P.powDefined 1 0 := by simpa using hi 1 0 one_ne_zero
  have h1 : P.powDefined 1 1 := by simpa using hi 1 1 one_ne_zero
  have h1' : P.powDefined 1 (-1) := by simpa using hi 1 (-1) one_ne_zero
  have h2' : P.powDefined 1 (-2) := by simpa using hi 1 (-2) one_ne_zero
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivRecHoldsF_result
    (fun s => if s = "a" then z else if s = "b" then 0 else if s = "p" then -2 else 1) 0 ?_ ?_ (fun Φ => ?_)
  · simp [rule1, CondF, DefinedF, evalF, ho]
  · refine .of_forall fun v => ?_
    simp [rule1, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hz, hW, h0,
      h1, h1', h2', one_add_one_eq_two]
  · simp [rule1, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom, hz, hW,
      h0, h1, h1', h2', h3]

/-- 8.9 #1 fails over `ℝ` at `a = e`, `b = 0`, `p = -2`, and the other metavariables `1`: the integrand is a defined
constant, and the result divides by `b`. -/
theorem rule1_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule1.heads rule1 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule1.heads hsup
  exact rule1_fails (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (by simp [Interp.withExt, Interp.real]) exp_one_mem_real
    realProductLog_exp_one (h E hE)

/-- 8.9 #1 fails over `ℂ` at `a = e`, `b = 0`, `p = -2`, and the other metavariables `1`: the integrand is a defined
constant, and the result divides by `b`. -/
theorem rule1_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule1.heads rule1 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule1.heads hsup
  exact rule1_fails (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (by simp [Interp.withExt, Interp.complex]) exp_one_mem_complex
    complexProductLog_exp_one (h E hE)

/-- RUBI 8.9 #2, strengthened: `b ≠ 0` is appended. -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_8_9_r2_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p")) (.pow (.app2 .add (.int 1) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int (-1)))))]
  independent := ["c", "a", "b", "p"]
  conditions := [.ge (.var "p") (.int (-1)),
    .ne (.var "b") (.int 0)]
  priority := 208043
  description := "RUBI 8.9 #2"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:2" "8 Special functions/8.9 Product logarithm function.m#2"

/-- The heads `rule2_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule2_nondegenerate.heads : List OSR.HeadSem := rule2.heads

theorem rule2_nondegenerate_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body rule2_nondegenerate.result
      rule2_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨-, hb⟩ := hcs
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

theorem rule2_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule2_nondegenerate.heads rule2_nondegenerate .real :=
  ⟨supported_real, fun E hE => rule2_nondegenerate_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule2_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule2_nondegenerate.heads rule2_nondegenerate .complex :=
  ⟨supported_complex, fun E hE => rule2_nondegenerate_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule2_fails [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D) (ho : I.lt (-1) 1)
    {z : 𝕜} (hz : z ∈ D)
    (hW : W z = 1) : ¬ AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result rule2.integrals := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k := K.int_defined
  have h0 : P.powDefined 1 0 := by simpa using hi 1 0 one_ne_zero
  have h1 : P.powDefined 1 1 := by simpa using hi 1 1 one_ne_zero
  have h1' : P.powDefined 1 (-1) := by simpa using hi 1 (-1) one_ne_zero
  have h2' : P.powDefined 1 (-2) := by simpa using hi 1 (-2) one_ne_zero
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivRecHoldsF_result
    (fun s => if s = "a" then z else if s = "b" then 0 else if s = "p" then 1 else 1) 0 ?_ ?_ (fun Φ => ?_)
  · simp [rule2, CondF, DefinedF, evalF, ho]
  · refine .of_forall fun v => ?_
    simp [rule2, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hz, hW, h0,
      h1, h1', h2', one_add_one_eq_two]
  · simp [rule2, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom, hz, hW,
      h0, h1, h1', h2', h3]

/-- 8.9 #2 fails over `ℝ` at `a = e`, `b = 0`, `p = 1`, and the other metavariables `1`: the integrand is a defined
constant, and the result divides by `b`. -/
theorem rule2_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule2.heads rule2 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule2.heads hsup
  exact rule2_fails (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (by simp [Interp.withExt, Interp.real]) exp_one_mem_real
    realProductLog_exp_one (h E hE)

/-- 8.9 #2 fails over `ℂ` at `a = e`, `b = 0`, `p = 1`, and the other metavariables `1`: the integrand is a defined
constant, and the result divides by `b`. -/
theorem rule2_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule2.heads rule2 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule2.heads hsup
  exact rule2_fails (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (by simp [Interp.withExt, Interp.complex]) exp_one_mem_complex
    complexProductLog_exp_one (h E hE)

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

/-- RUBI 8.9 #8, strengthened: `m + n p + 1 ≠ 0` is appended. -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_8_9_r8_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.int 1) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.int (-1)))))]
  independent := ["m", "c", "a", "n", "p"]
  conditions := [.or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.nint (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.nint (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.gt (.int 0) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.nint (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.gt (.int 0) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.gt (.int 0) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0)]
  priority := 208049
  description := "RUBI 8.9 #8"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:8" "8 Special functions/8.9 Product logarithm function.m#8"

/-- The heads `rule8_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule8_nondegenerate.heads : List OSR.HeadSem := rule8.heads

theorem rule8_nondegenerate_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body rule8_nondegenerate.result
      rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hM, ⟨hN, hD⟩, hP⟩ := hF
  have hm1 : m + n * p + 1 ≠ 0 := hcs.2.2.2.2.2.2.2.2.2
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

theorem rule8_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule8_nondegenerate.heads rule8_nondegenerate .real :=
  ⟨supported_real, fun E hE => rule8_nondegenerate_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule8_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule8_nondegenerate.heads rule8_nondegenerate .complex :=
  ⟨supported_complex, fun E hE => rule8_nondegenerate_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule8_fails [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D)
    {z : 𝕜} (hz : z ∈ D)
    (hW : W z = 1) : ¬ AntiderivRecHoldsF I P "x" rule8.conditions
      rule8.body rule8.result rule8.integrals := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k := K.int_defined
  have h0 : P.powDefined 1 0 := by simpa using hi 1 0 one_ne_zero
  have h1 : P.powDefined 1 1 := by simpa using hi 1 1 one_ne_zero
  have h1' : P.powDefined 1 (-1) := by simpa using hi 1 (-1) one_ne_zero
  have h2' : P.powDefined 1 (-2) := by simpa using hi 1 (-2) one_ne_zero
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivRecHoldsF_result
    (fun s => if s = "a" then z else if s = "n" then 0 else if s = "m" then -1 else 1) 1 ?_ ?_ (fun Φ => ?_)
  · simp [rule8, CondF, DefinedF, evalF]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv0 : P.powDefined v 0 := by simpa using hi v 0 hv
    have hv1 : P.powDefined v 1 := by simpa using hi v 1 hv
    have hv2 : P.powDefined v (-1) := by simpa using hi v (-1) hv
    have hv3 : P.pow v 0 = 1 := by simpa using K.pow_int v 0
    simp [rule8, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hz, hW, h0,
      h1, h1', h2', one_add_one_eq_two, hv, hv0, hv1, hv2, hv3]
  · simp [rule8, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom, hz, hW,
      h0, h1, h1', h2', h3]

/-- 8.9 #8 fails over `ℝ` at `a = e`, `m = -1`, `n = 0`, and `c = p = 1`: the integrand is `1 / x` near
`x = 1`, and the result divides by `m + n p + 1 = 0`. -/
theorem rule8_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule8.heads rule8 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule8.heads hsup
  exact rule8_fails (PowerCalc.realWith E) (ProductLogCalc.real hE) exp_one_mem_real
    realProductLog_exp_one (h E hE)

/-- 8.9 #8 fails over `ℂ` at `a = e`, `m = -1`, `n = 0`, and `c = p = 1`: the integrand is `1 / x` near
`x = 1`, and the result divides by `m + n p + 1 = 0`. -/
theorem rule8_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule8.heads rule8 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule8.heads hsup
  exact rule8_fails (PowerCalc.complexWith E) (ProductLogCalc.complex hE) exp_one_mem_complex
    complexProductLog_exp_one (h E hE)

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
  · simp [rule11]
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
    {z : 𝕜} (hz : z ∈ D)
    (hW : W z = 1) : ¬ AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body rule12.result
      rule12.integrals := by
  intro h
  have h4 : (2 : 𝕜) + 2 = 4 := by norm_num
  have h := ((h (fun s => if s = "a" then z else if s = "b" then 0 else 2) (by simp [rule12]) 0
    (.of_forall fun v => by
      simp [rule12, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hz, hW, h4])).2
    (fun _ v => v * 4⁻¹) (by
      simpa [rule12, evalF, evalArgsF, wc.head, hW, h4, K.pow_neg_one] using
        (hasDerivAt_id (0 : 𝕜)).mul_const (4⁻¹ : 𝕜))).2
  simp [rule12, evalF, evalArgsF, recEnv, wc.head, hW, h4, K.pow_neg_one] at h
  have h' : HasDerivAt (fun v : 𝕜 => 2 * v + -(v * 4⁻¹)) (2 * 1 + -(1 * 4⁻¹)) 0 :=
    ((hasDerivAt_id' (0 : 𝕜)).const_mul 2).fun_add ((hasDerivAt_id' (0 : 𝕜)).mul_const _).fun_neg
  have := h.unique h'
  norm_num at this

/-- 8.9 #12 fails over `ℝ` at `a = e`, `b = 0`, and `d = 2`: the integrand is the constant `1/4`,
and the derivative of the result is `2 - 1/4`.  RUBI's first term `d x` should be `x / d`. -/
theorem rule12_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule12.heads rule12 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule12.heads hsup
  exact rule12_fails (PowerCalc.realWith E) (ProductLogCalc.real hE) exp_one_mem_real
    realProductLog_exp_one (h E hE)

/-- 8.9 #12 fails over `ℂ` at `a = e`, `b = 0`, and `d = 2`: the integrand is the constant `1/4`,
and the derivative of the result is `2 - 1/4`.  RUBI's first term `d x` should be `x / d`. -/
theorem rule12_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule12.heads rule12 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule12.heads hsup
  exact rule12_fails (PowerCalc.complexWith E) (ProductLogCalc.complex hE) exp_one_mem_complex
    complexProductLog_exp_one (h E hE)

/-- RUBI 8.9 #13, strengthened: `b ≠ 0` is appended. -/
def rule13_nondegenerate : CRule where
  id := "integration.rubi_8_9_r13_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "p")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1)))))]
  independent := ["c", "a", "b", "p", "d"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208054
  description := "RUBI 8.9 #13"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:13" "8 Special functions/8.9 Product logarithm function.m#13"

/-- The heads `rule13_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule13_nondegenerate.heads : List OSR.HeadSem := rule13.heads

theorem rule13_nondegenerate_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body rule13_nondegenerate.result
      rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨-, hb⟩ := hcs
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

theorem rule13_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule13_nondegenerate.heads rule13_nondegenerate .real :=
  ⟨supported_real, fun E hE => rule13_nondegenerate_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule13_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule13_nondegenerate.heads rule13_nondegenerate .complex :=
  ⟨supported_complex, fun E hE => rule13_nondegenerate_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule13_fails [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D) (ho : I.lt 0 1)
    {z : 𝕜} (hz : z ∈ D)
    (hW : W z = 1) : ¬ AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result rule13.integrals := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k := K.int_defined
  have h0 : P.powDefined 1 0 := by simpa using hi 1 0 one_ne_zero
  have h1 : P.powDefined 1 1 := by simpa using hi 1 1 one_ne_zero
  have h1' : P.powDefined 1 (-1) := by simpa using hi 1 (-1) one_ne_zero
  have h2' : P.powDefined 1 (-2) := by simpa using hi 1 (-2) one_ne_zero
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivRecHoldsF_result
    (fun s => if s = "a" then z else if s = "b" then 0 else if s = "p" then 1 else 1) 0 ?_ ?_ (fun Φ => ?_)
  · simp [rule13, CondF, DefinedF, evalF, ho]
  · refine .of_forall fun v => ?_
    simp [rule13, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hz, hW, h0,
      h1, h1', h2', one_add_one_eq_two]
  · simp [rule13, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom, hz, hW,
      h0, h1, h1', h2', h3]

/-- 8.9 #13 fails over `ℝ` at `a = e`, `b = 0`, `p = 1`, and the other metavariables `1`: the integrand is a defined
constant, and the result divides by `b`. -/
theorem rule13_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule13.heads rule13 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule13.heads hsup
  exact rule13_fails (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (by simp [Interp.withExt, Interp.real]) exp_one_mem_real
    realProductLog_exp_one (h E hE)

/-- 8.9 #13 fails over `ℂ` at `a = e`, `b = 0`, `p = 1`, and the other metavariables `1`: the integrand is a defined
constant, and the result divides by `b`. -/
theorem rule13_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule13.heads rule13 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule13.heads hsup
  exact rule13_fails (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (by simp [Interp.withExt, Interp.complex]) exp_one_mem_complex
    complexProductLog_exp_one (h E hE)

/-- RUBI 8.9 #15, strengthened: `b ≠ 0` is appended. -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_8_9_r15_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int 2)) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.var "c")) (.int 2)) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  independent := ["c", "a", "b", "d"]
  conditions := [.gt (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208056
  description := "RUBI 8.9 #15"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:15" "8 Special functions/8.9 Product logarithm function.m#15"

/-- The heads `rule15_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule15_nondegenerate.heads : List OSR.HeadSem := rule15.heads

theorem rule15_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D) (rc : RootCalc I)
    {erf erfi : 𝕜 → 𝕜} (ec : ErfCalc I erf erfi)
    (hE : ∀ z, I.ext.head ⟨"rubi1", "Erfi"⟩ [z] = erfi z ∧ I.ext.headDefined ⟨"rubi1", "Erfi"⟩ [z]) :
    AntiderivHoldsUnderF I P "x" rule15_nondegenerate.conditions
      rule15_nondegenerate.body
      rule15_nondegenerate.result := by
  intro env hcs t hF
  simp [rule15_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom,
    K.pow_neg_one, (hE _).1, (hE _).2] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc0, hb⟩ := hcs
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

theorem rule15_nondegenerate_supported_real : Supported HeadSem.real rule15_nondegenerate.heads := by
  simp [Supported, rule15_nondegenerate.heads, rule15.heads, Heads.erfi, Heads.productLog]

theorem rule15_nondegenerate_supported_complex : Supported HeadSem.complex rule15_nondegenerate.heads := by
  simp [Supported, rule15_nondegenerate.heads, rule15.heads, Heads.erfi, Heads.productLog]

theorem rule15_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule15_nondegenerate.heads rule15_nondegenerate .real := by
  refine ⟨rule15_nondegenerate_supported_real, fun E hE => ?_⟩
  have h := hE Heads.erfi (by simp [rule15_nondegenerate.heads, rule15.heads]) _ rfl
  simp only [Ext.Gives, Heads.erfi] at h
  exact rule15_nondegenerate_holdsF (PowerCalc.realWith E)
    (ProductLogCalc.real fun g hg => hE g (by simp_all [rule15_nondegenerate.heads, rule15.heads]))
    (RootCalc.real E) (ErfCalc.real E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

theorem rule15_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule15_nondegenerate.heads rule15_nondegenerate .complex := by
  refine ⟨rule15_nondegenerate_supported_complex, fun E hE => ?_⟩
  have h := hE Heads.erfi (by simp [rule15_nondegenerate.heads, rule15.heads]) _ rfl
  simp only [Ext.Gives, Heads.erfi] at h
  exact rule15_nondegenerate_holdsF (PowerCalc.complexWith E)
    (ProductLogCalc.complex fun g hg => hE g (by simp_all [rule15_nondegenerate.heads, rule15.heads]))
    (RootCalc.complex E) (ErfCalc.complex E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

/-- RUBI 8.9 #16, strengthened: `b ≠ 0` is appended. -/
def rule16_nondegenerate : CRule where
  id := "integration.rubi_8_9_r16_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int 2)) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.var "c")) (.int 2)) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  independent := ["c", "a", "b", "d"]
  conditions := [.gt (.int 0) (.var "c"),
    .ne (.var "b") (.int 0)]
  priority := 208057
  description := "RUBI 8.9 #16"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:16" "8 Special functions/8.9 Product logarithm function.m#16"

/-- The heads `rule16_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule16_nondegenerate.heads : List OSR.HeadSem := rule16.heads

theorem rule16_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D) (rc : RootCalc I)
    {erf erfi : 𝕜 → 𝕜} (ec : ErfCalc I erf erfi)
    (hE : ∀ z, I.ext.head ⟨"rubi1", "Erf"⟩ [z] = erf z ∧ I.ext.headDefined ⟨"rubi1", "Erf"⟩ [z]) :
    AntiderivHoldsUnderF I P "x" rule16_nondegenerate.conditions
      rule16_nondegenerate.body
      rule16_nondegenerate.result := by
  intro env hcs t hF
  simp [rule16_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom,
    K.pow_neg_one, (hE _).1, (hE _).2] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc0, hb⟩ := hcs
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

theorem rule16_nondegenerate_supported_real : Supported HeadSem.real rule16_nondegenerate.heads := by
  simp [Supported, rule16_nondegenerate.heads, rule16.heads, Heads.erf, Heads.productLog]

theorem rule16_nondegenerate_supported_complex : Supported HeadSem.complex rule16_nondegenerate.heads := by
  simp [Supported, rule16_nondegenerate.heads, rule16.heads, Heads.erf, Heads.productLog]

theorem rule16_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule16_nondegenerate.heads rule16_nondegenerate .real := by
  refine ⟨rule16_nondegenerate_supported_real, fun E hE => ?_⟩
  have h := hE Heads.erf (by simp [rule16_nondegenerate.heads, rule16.heads]) _ rfl
  simp only [Ext.Gives, Heads.erf] at h
  exact rule16_nondegenerate_holdsF (PowerCalc.realWith E)
    (ProductLogCalc.real fun g hg => hE g (by simp_all [rule16_nondegenerate.heads, rule16.heads]))
    (RootCalc.real E) (ErfCalc.real E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

theorem rule16_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule16_nondegenerate.heads rule16_nondegenerate .complex := by
  refine ⟨rule16_nondegenerate_supported_complex, fun E hE => ?_⟩
  have h := hE Heads.erf (by simp [rule16_nondegenerate.heads, rule16.heads]) _ rfl
  simp only [Ext.Gives, Heads.erf] at h
  exact rule16_nondegenerate_holdsF (PowerCalc.complexWith E)
    (ProductLogCalc.complex fun g hg => hE g (by simp_all [rule16_nondegenerate.heads, rule16.heads]))
    (RootCalc.complex E) (ErfCalc.complex E) fun z => ⟨(h [z]).1, (h [z]).2.2 trivial⟩

/-- RUBI 8.9 #17, strengthened: `b ≠ 0` is appended. -/
def rule17_nondegenerate : CRule where
  id := "integration.rubi_8_9_r17_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1)))))]
  independent := ["c", "a", "b", "p", "d"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "b") (.int 0)]
  priority := 208058
  description := "RUBI 8.9 #17"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:17" "8 Special functions/8.9 Product logarithm function.m#17"

/-- The heads `rule17_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule17_nondegenerate.heads : List OSR.HeadSem := rule17.heads

theorem rule17_nondegenerate_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body rule17_nondegenerate.result
      rule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨hp, hb⟩ := hcs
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

theorem rule17_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule17_nondegenerate.heads rule17_nondegenerate .real :=
  ⟨supported_real, fun E hE => rule17_nondegenerate_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (ordCalc_realWith E)⟩

theorem rule17_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule17_nondegenerate.heads rule17_nondegenerate .complex :=
  ⟨supported_complex, fun E hE => rule17_nondegenerate_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (ordCalc_complexWith E)⟩

theorem rule17_fails [CharZero 𝕜] (K : PowerCalc I P) (wc : ProductLogCalc I W D) (ho : I.lt (-2) (-1))
    {z : 𝕜} (hz : z ∈ D)
    (hW : W z = 1) : ¬ AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body rule17.result rule17.integrals := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k := K.int_defined
  have h0 : P.powDefined 1 0 := by simpa using hi 1 0 one_ne_zero
  have h1 : P.powDefined 1 1 := by simpa using hi 1 1 one_ne_zero
  have h1' : P.powDefined 1 (-1) := by simpa using hi 1 (-1) one_ne_zero
  have h2' : P.powDefined 1 (-2) := by simpa using hi 1 (-2) one_ne_zero
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivRecHoldsF_result
    (fun s => if s = "a" then z else if s = "b" then 0 else if s = "p" then -2 else 1) 0 ?_ ?_ (fun Φ => ?_)
  · simp [rule17, CondF, DefinedF, evalF, ho]
  · refine .of_forall fun v => ?_
    simp [rule17, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hz, hW, h0,
      h1, h1', h2', one_add_one_eq_two]
  · simp [rule17, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom, hz, hW,
      h0, h1, h1', h2', h3]

/-- 8.9 #17 fails over `ℝ` at `a = e`, `b = 0`, `p = -2`, and the other metavariables `1`: the integrand is a defined
constant, and the result divides by `b`. -/
theorem rule17_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule17.heads rule17 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule17.heads hsup
  exact rule17_fails (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (by simp [Interp.withExt, Interp.real]) exp_one_mem_real
    realProductLog_exp_one (h E hE)

/-- 8.9 #17 fails over `ℂ` at `a = e`, `b = 0`, `p = -2`, and the other metavariables `1`: the integrand is a defined
constant, and the result divides by `b`. -/
theorem rule17_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule17.heads rule17 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule17.heads hsup
  exact rule17_fails (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (by simp [Interp.withExt, Interp.complex]) exp_one_mem_complex
    complexProductLog_exp_one (h E hE)

theorem rule22_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivHoldsUnderF I P "x" rule22.conditions
      rule22.body rule22.result := by
  intro env hcs t hF
  simp [rule22, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  rename' hcs => hnp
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
  obtain ⟨-, hnp⟩ := hcs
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

end OSR.Rubi.S8_9
