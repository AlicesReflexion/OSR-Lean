module

public import OSR.Rubi.C8.S8_8.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
polylogarithm (`PolyLogCalc`, in `OSR.Toolkit.PolyLog`); the statements over ℝ and over ℂ are its
two instances. -/

namespace OSR.Rubi.S8_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule2_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body
      rule2.result rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨⟨hp, hq⟩, hD⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow_pow (s := n + -1) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := ((hasDerivAt_id' t).fun_mul hL).fun_add (hΦ.const_mul (-(p * q)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  field_simp
  ring

theorem rule2_v2fractional_real :
    CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨polyLog_supported_real, fun E hE => rule2_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule2_v2fractional_complex :
    CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule2_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

/-- RUBI 8.8 #2, strengthened: `p ≠ 0` and `q ≠ 0` are appended. -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_8_8_r2_nondegenerate"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:2"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))]
  independent := ["n", "a", "b", "p", "q"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208017
  description := "RUBI 8.8 #2"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:2" "8 Special functions/8.8 Polylogarithm function.m#2"

/-- The heads `rule3_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule3_nondegenerate.heads : List OSR.HeadSem := rule3.heads

theorem rule3_nondegenerate_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
      rule3_nondegenerate.result rule3_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨⟨hp, hq⟩, hD⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨-, hp0, hq0⟩ := hcs
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  have H := (((hasDerivAt_id' t).fun_mul hL).mul_const (q⁻¹ * p⁻¹)).fun_add
    (hΦ.const_mul (-(q⁻¹ * p⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  field_simp
  ring

theorem rule3_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule3_nondegenerate.heads rule3_nondegenerate .real :=
  ⟨polyLog_supported_real, fun E hE => rule3_nondegenerate_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule3_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule3_nondegenerate.heads rule3_nondegenerate .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule3_nondegenerate_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule3_fails [CharZero 𝕜] (K : PowerCalc I P) (lc : PolyLogCalc I L D) (h0 : (0 : 𝕜) ∈ D)
    (ho : I.lt (-2) (-1)) :
    ¬ AntiderivRecHoldsF I P "x" rule3.conditions rule3.body
      rule3.result rule3.integrals := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ u : 𝕜, u ≠ 0 → P.powDefined u 0 ∧ P.powDefined u 1 ∧ P.powDefined u (-1) :=
    fun u hu => ⟨by simpa using K.int_defined u 0 hu, K.defined_one hu, K.defined_neg_one hu⟩
  have h1 := hi 1 one_ne_zero
  have hP0 : ∀ u : 𝕜, P.pow u 0 = 1 := fun u => by simpa using K.pow_int u 0
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivRecHoldsF_result
    (fun s => if s = "p" then 0 else if s = "a" then 0 else if s = "n" then -2 else 1) 1 ?_ ?_ (fun Φ => ?_)
  · simp [rule3, CondF, DefinedF, evalF, ho]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv' := hi v hv
    simp [rule3, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, h0, h1, hv, hv', hP0,
      K.pow_one]
  · simp [rule3, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, h0, h1, h3, hP0,
      K.pow_one]

/-- 8.8 #2 fails over `ℝ` at `p = 0`, `a = 0`, `n = -2`, `b = q = 1`: the integrand is
defined, and the result divides by `p q`. -/
theorem rule3_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule3.heads rule3 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule3.heads hsup
  exact rule3_fails (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (by simp)
    (by simp [Interp.withExt, Interp.real]) (h E hE)

/-- 8.8 #2 fails over `ℂ` at `p = 0`, `a = 0`, `n = -2`, `b = q = 1`: the integrand is
defined, and the result divides by `p q`. -/
theorem rule3_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule3.heads rule3 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule3.heads hsup
  exact rule3_fails (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (by simp [Heads.polyLogPlane])
    (by simp [Interp.withExt, Interp.complex]) (h E hE)

/-- RUBI 8.8 #4, strengthened: `e ≠ 0` and `p ≠ 0` are appended. -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_8_8_r4_nondegenerate"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.pow (.app2 .mul (.var "e") (.var "p")) (.int (-1))))
  independent := ["n", "c", "a", "b", "p", "d", "e"]
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e")),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208019
  description := "RUBI 8.8 #4"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:4" "8 Special functions/8.8 Polylogarithm function.m#4"

/-- The heads `rule5_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule5_nondegenerate.heads : List OSR.HeadSem := rule5.heads

theorem rule5_nondegenerate_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
      rule5_nondegenerate.result := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨hde, he, hp0⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hE⟩ := hF
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hv := K.ne_of_closed_neg_one hE.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (lc.hasDerivAt_affine_pow (s := n) K hp.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hp.self_of_nhds)).mul_const (p⁻¹ * e⁻¹)
  refine H.congr_deriv ?_
  have hz : b * (d + e * t) = e * (a + b * t) := by linear_combination hde
  generalize L n _ = l at *
  rw [← div_eq_mul_inv l, eq_div_iff hv]
  field_simp
  linear_combination l * hz

theorem rule5_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule5_nondegenerate.heads rule5_nondegenerate .real :=
  ⟨polyLog_supported_real, fun E hE => rule5_nondegenerate_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule5_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule5_nondegenerate.heads rule5_nondegenerate .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule5_nondegenerate_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule5_fails [CharZero 𝕜] (K : PowerCalc I P) (lc : PolyLogCalc I L D) (h0 : (0 : 𝕜) ∈ D) :
    ¬ AntiderivHoldsUnderF I P "x" rule5.conditions rule5.body
      rule5.result := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ u : 𝕜, u ≠ 0 → P.powDefined u 0 ∧ P.powDefined u 1 ∧ P.powDefined u (-1) :=
    fun u hu => ⟨by simpa using K.int_defined u 0 hu, K.defined_one hu, K.defined_neg_one hu⟩
  have h1 := hi 1 one_ne_zero
  have hP0 : ∀ u : 𝕜, P.pow u 0 = 1 := fun u => by simpa using K.pow_int u 0
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivHoldsUnderF_result
    (fun s => if s = "e" then 0 else if s = "b" then 0 else if s = "c" then 0 else 1) 1 ?_ ?_ ?_
  · simp [rule5, CondF, DefinedF, evalF]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv' := hi v hv
    simp [rule5, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, h0, h1, hv, hv', hP0,
      K.pow_one]
  · simp [rule5, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, h0, h1, h3, hP0,
      K.pow_one]

/-- 8.8 #4 fails over `ℝ` at `b = e = 0`, `c = 0`, and the other metavariables `1`: the integrand is
defined, and the result divides by `e p`. -/
theorem rule5_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule5.heads rule5 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule5.heads hsup
  exact rule5_fails (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (by simp) (h E hE)

/-- 8.8 #4 fails over `ℂ` at `b = e = 0`, `c = 0`, and the other metavariables `1`: the integrand is
defined, and the result divides by `e p`. -/
theorem rule5_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule5.heads rule5 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule5.heads hsup
  exact rule5_fails (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (by simp [Heads.polyLogPlane]) (h E hE)

/-- RUBI 8.8 #5, strengthened: `p ≠ 0` and `q ≠ 0` are appended. -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_8_8_r5_nondegenerate"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1))))
  independent := ["n", "a", "b", "p", "q"]
  conditions := [.ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208020
  description := "RUBI 8.8 #5"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:5" "8 Special functions/8.8 Polylogarithm function.m#5"

/-- The heads `rule6_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule6_nondegenerate.heads : List OSR.HeadSem := rule6.heads

theorem rule6_nondegenerate_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
      rule6_nondegenerate.result := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨hp0, hq0⟩ := hcs
  obtain ⟨⟨⟨hp, hq⟩, hD⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)).mul_const (q⁻¹ * p⁻¹)
  refine H.congr_deriv ?_
  field_simp

theorem rule6_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule6_nondegenerate.heads rule6_nondegenerate .real :=
  ⟨polyLog_supported_real, fun E hE => rule6_nondegenerate_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule6_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule6_nondegenerate.heads rule6_nondegenerate .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule6_nondegenerate_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule6_fails [CharZero 𝕜] (K : PowerCalc I P) (lc : PolyLogCalc I L D) (h0 : (0 : 𝕜) ∈ D) :
    ¬ AntiderivHoldsUnderF I P "x" rule6.conditions rule6.body
      rule6.result := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ u : 𝕜, u ≠ 0 → P.powDefined u 0 ∧ P.powDefined u 1 ∧ P.powDefined u (-1) :=
    fun u hu => ⟨by simpa using K.int_defined u 0 hu, K.defined_one hu, K.defined_neg_one hu⟩
  have h1 := hi 1 one_ne_zero
  have hP0 : ∀ u : 𝕜, P.pow u 0 = 1 := fun u => by simpa using K.pow_int u 0
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivHoldsUnderF_result
    (fun s => if s = "p" then 0 else if s = "a" then 0 else 1) 1 ?_ ?_ ?_
  · simp [rule6, CondF, DefinedF, evalF]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv' := hi v hv
    simp [rule6, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, h0, h1, hv, hv', hP0,
      K.pow_one]
  · simp [rule6, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, h0, h1, h3, hP0,
      K.pow_one]

/-- 8.8 #5 fails over `ℝ` at `p = 0`, `a = 0`, and the other metavariables `1`: the integrand is
defined, and the result divides by `p q`. -/
theorem rule6_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule6.heads rule6 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule6.heads hsup
  exact rule6_fails (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (by simp) (h E hE)

/-- 8.8 #5 fails over `ℂ` at `p = 0`, `a = 0`, and the other metavariables `1`: the integrand is
defined, and the result divides by `p q`. -/
theorem rule6_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule6.heads rule6 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule6.heads hsup
  exact rule6_fails (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (by simp [Heads.polyLogPlane]) (h E hE)

theorem rule7_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body
      rule7.result rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨hm, ⟨hp, hq⟩, hD⟩ := hF
  have hdt := K.ne_zero _ _ hm.self_of_nhds
  have hd := left_ne_zero_of_mul hdt
  have ht := right_ne_zero_of_mul hdt
  have hm' := hm.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hcs.1 (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hM := K.hasDerivAt_scale hm'.self_of_nhds
  have hL := lc.hasDerivAt_pow_pow (s := n + -1) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := ((hM.fun_mul hL).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add
    (hΦ.const_mul (-(p * q * (m + 1)⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_one m hdt]
  field_simp
  ring

theorem rule7_v2fractional_real :
    CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨polyLog_supported_real, fun E hE => rule7_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule7_v2fractional_complex :
    CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule7_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

/-- RUBI 8.8 #7, strengthened: `p ≠ 0` and `q ≠ 0` are appended. -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_8_8_r7_nondegenerate"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "p")) (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))))]
  independent := ["d", "m", "n", "a", "b", "p", "q"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208022
  description := "RUBI 8.8 #7"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:7" "8 Special functions/8.8 Polylogarithm function.m#7"

/-- The heads `rule8_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule8_nondegenerate.heads : List OSR.HeadSem := rule8.heads

theorem rule8_nondegenerate_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions rule8_nondegenerate.body
      rule8_nondegenerate.result rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨hm, ⟨hp, hq⟩, hD⟩ := hF
  have hdt := K.ne_zero _ _ hm.self_of_nhds
  have hd := left_ne_zero_of_mul hdt
  have ht := right_ne_zero_of_mul hdt
  have hm' := hm.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hcs.1 (by linear_combination h)
  obtain ⟨-, -, hp0, hq0⟩ := hcs
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hM := K.hasDerivAt_scale hm'.self_of_nhds
  have hL := lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  have H := ((hM.fun_mul hL).mul_const (q⁻¹ * (p⁻¹ * d⁻¹))).fun_add
    (hΦ.const_mul ((-1 + -m) * (q⁻¹ * p⁻¹)))
  refine H.congr_deriv ?_
  rw [K.pow_add_one m hdt]
  field_simp
  ring

theorem rule8_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule8_nondegenerate.heads rule8_nondegenerate .real :=
  ⟨polyLog_supported_real, fun E hE => rule8_nondegenerate_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule8_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule8_nondegenerate.heads rule8_nondegenerate .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule8_nondegenerate_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule8_fails [CharZero 𝕜] (K : PowerCalc I P) (lc : PolyLogCalc I L D) (h0 : (0 : 𝕜) ∈ D)
    (ho : I.lt (-2) (-1)) :
    ¬ AntiderivRecHoldsF I P "x" rule8.conditions rule8.body
      rule8.result rule8.integrals := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ u : 𝕜, u ≠ 0 → P.powDefined u 0 ∧ P.powDefined u 1 ∧ P.powDefined u (-1) :=
    fun u hu => ⟨by simpa using K.int_defined u 0 hu, K.defined_one hu, K.defined_neg_one hu⟩
  have h1 := hi 1 one_ne_zero
  have hP0 : ∀ u : 𝕜, P.pow u 0 = 1 := fun u => by simpa using K.pow_int u 0
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  have hm1 : ¬(1 : 𝕜) = -1 := fun h => h2 (by linear_combination h)
  refine not_antiderivRecHoldsF_result
    (fun s => if s = "p" then 0 else if s = "a" then 0 else if s = "n" then -2 else 1) 1 ?_ ?_ (fun Φ => ?_)
  · simp [rule8, CondF, DefinedF, evalF, ho, hm1]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv' := hi v hv
    simp [rule8, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, h0, h1, hv, hv', hP0,
      K.pow_one]
  · simp [rule8, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, h0, h1, h3, hP0,
      K.pow_one]

/-- 8.8 #7 fails over `ℝ` at `p = 0`, `a = 0`, `n = -2`, and the other metavariables `1`: the integrand is
defined, and the result divides by `d p q`. -/
theorem rule8_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule8.heads rule8 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule8.heads hsup
  exact rule8_fails (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (by simp)
    (by simp [Interp.withExt, Interp.real]) (h E hE)

/-- 8.8 #7 fails over `ℂ` at `p = 0`, `a = 0`, `n = -2`, and the other metavariables `1`: the integrand is
defined, and the result divides by `d p q`. -/
theorem rule8_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule8.heads rule8 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule8.heads hsup
  exact rule8_fails (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (by simp [Heads.polyLogPlane])
    (by simp [Interp.withExt, Interp.complex]) (h E hE)

theorem rule4_holdsF (lc : PolyLogCalc I L D) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body
      rule4.result rule4.integrals := by
  intro env _ t hF
  simp [rule4, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rule4_v2fractional_real :
    CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨polyLog_supported_real, fun _ hE => rule4_holdsF (PolyLogCalc.real hE)⟩

theorem rule4_v2fractional_complex :
    CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨polyLog_supported_complex, fun _ hE => rule4_holdsF (PolyLogCalc.complex hE)⟩

theorem rule9_holdsF (lc : PolyLogCalc I L D) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body
      rule9.result rule9.integrals := by
  intro env _ t hF
  simp [rule9, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rule9_v2fractional_real :
    CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨polyLog_supported_real, fun _ hE => rule9_holdsF (PolyLogCalc.real hE)⟩

theorem rule9_v2fractional_complex :
    CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨polyLog_supported_complex, fun _ hE => rule9_holdsF (PolyLogCalc.complex hE)⟩

/-- RUBI 8.8 #9, strengthened: `p` is free of `x`, and `p ≠ 0` and `q ≠ 0` are appended. -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_8_8_r9_nondegenerate"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.var "r")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.var "r")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "r")) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "m", "r", "n", "a", "b", "p", "q"]
  conditions := [.gt (.var "r") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208024
  description := "RUBI 8.8 #9"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:9" "8 Special functions/8.8 Polylogarithm function.m#9"

/-- The heads `rule10_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule10_nondegenerate.heads : List OSR.HeadSem := rule10.heads

theorem rule10_nondegenerate_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P)
    (G : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions rule10_nondegenerate.body
      rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "m" = m, env "r" = r, env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨-, hp0, hq0⟩ := hcs
  obtain ⟨⟨⟨⟨hm, hl⟩, hr⟩, ⟨hp, hq⟩, hD⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  have hr' := hr.mono fun _ h => K.defined_add_neg_one h
  have hln := K.ne_zero _ _ hr.self_of_nhds
  have hcm := G.ln_ne _ hl.self_of_nhds
  have hc := left_ne_zero_of_mul hcm
  have hxm := right_ne_zero_of_mul hcm
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hR := K.hasDerivAt_comp' (f := fun v => I.ln (c * P.pow v m)) hr.self_of_nhds
    (chain (f := fun v => c * P.pow v m) (G.ln _ hl.self_of_nhds)
      ((K.hasDerivAt_var hm.self_of_nhds).const_mul c))
  have hL := lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  have H := ((hR.fun_mul hL).mul_const (q⁻¹ * p⁻¹)).fun_add
    (hΦ.const_mul (-(m * r * (q⁻¹ * p⁻¹))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one r hln]
  field_simp
  ring

theorem rule10_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule10_nondegenerate.heads rule10_nondegenerate .real :=
  ⟨polyLog_supported_real, fun E hE => rule10_nondegenerate_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E) (LogCalc.realWith E)⟩

theorem rule11_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body
      rule11.result rule11.integrals := by
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hp, hD⟩ := hF
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hu' := hp.mono fun x hx => (Or.inl (K.ne_zero _ _ hx) :
    ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1))
  refine ⟨by tauto, fun Φ hΦ hΨ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_affine_pow (s := n + -1) K hp.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hp.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := (((hasDerivAt_id' t).fun_mul hL).fun_add (hΦ.const_mul (-p))).fun_add
    (hΨ.const_mul (a * p))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  field_simp
  ring

theorem rule11_v2fractional_real :
    CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨polyLog_supported_real, fun E hE => rule11_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule11_v2fractional_complex :
    CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule11_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule18_holdsF [CharZero 𝕜] (K : PowerCalc I P) (lc : PolyLogCalc I L D) :
    AntiderivHoldsUnderF I P "x" rule18.conditions rule18.body
      rule18.result := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "e" = e at *
  obtain rfl : e = -c := by linear_combination hcs
  obtain ⟨⟨hl, hD⟩, hx⟩ := hF
  have ht := K.ne_of_closed_neg_one hx.self_of_nhds
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨by tauto, ?_⟩
  have hL := lc.hasDerivAt_mul (g := fun v => v) (s := 1) hD.self_of_nhds ht (hasDerivAt_id' t)
  rw [one_add_one_eq_two, lc.one _ hD.self_of_nhds] at hL
  have H := ((hL.fun_pow 2).mul_const (2 : 𝕜)⁻¹).fun_neg
  simp only [K.pow_two]
  refine H.congr_deriv ?_
  rw [show 1 + -c * t = 1 - c * t by ring]
  push_cast
  field_simp

theorem rule18_v2fractional_real :
    CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨polyLog_supported_real, fun E hE => rule18_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)⟩

theorem rule18_v2fractional_complex :
    CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule18_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)⟩

theorem rule19_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body
      rule19.result rule19.integrals := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "e" = e, env "g" = g, env "h" = h at *
  refine ⟨by tauto, fun Φ hΦ hΨ => ?_⟩
  refine ((hΦ.const_mul g).fun_add (hΨ.const_mul h)).congr_deriv ?_
  ring

theorem rule19_v2fractional_real :
    CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨polyLog_supported_real, fun E hE => rule19_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)⟩

theorem rule19_v2fractional_complex :
    CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule19_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)⟩

/-- RUBI 8.8 #21, strengthened: `b c p log F ≠ 0` is appended. -/
def rule25_nondegenerate : CRule where
  id := "integration.rubi_8_8_r21_nondegenerate"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:21"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))]))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))])) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["n", "d", "F", "c", "a", "b", "p"]
  conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app1 .ln (.var "F"))) (.int 0)]
  priority := 208038
  description := "RUBI 8.8 #21"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:21" "8 Special functions/8.8 Polylogarithm function.m#21"

/-- The heads `rule25_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule25_nondegenerate.heads : List OSR.HeadSem := rule25.heads

theorem rule25_nondegenerate_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule25_nondegenerate.conditions rule25_nondegenerate.body
      rule25_nondegenerate.result := by
  intro env hcs t hF
  simp [rule25_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "d" = d, env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hF0, ⟨⟨hb, hc⟩, hp0⟩, hl⟩ := hcs
  obtain ⟨⟨hE, hp⟩, hD⟩ := hF
  refine ⟨by tauto, ?_⟩
  have H := (lc.hasDerivAt_exp_pow (s := n) K A hF0 hp.self_of_nhds hD.self_of_nhds).mul_const
    ((I.ln F)⁻¹ * (p⁻¹ * (c⁻¹ * b⁻¹)))
  refine H.congr_deriv ?_
  field_simp

theorem rule25_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule25_nondegenerate.heads rule25_nondegenerate .real :=
  ⟨polyLog_supported_real, fun E hE => rule25_nondegenerate_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule25_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule25_nondegenerate.heads rule25_nondegenerate .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule25_nondegenerate_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule25_fails [CharZero 𝕜] (K : PowerCalc I P) (lc : PolyLogCalc I L D) (h0 : (0 : 𝕜) ∈ D) :
    ¬ AntiderivHoldsUnderF I P "x" rule25.conditions rule25.body
      rule25.result := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ u : 𝕜, u ≠ 0 → P.powDefined u 0 ∧ P.powDefined u 1 ∧ P.powDefined u (-1) :=
    fun u hu => ⟨by simpa using K.int_defined u 0 hu, K.defined_one hu, K.defined_neg_one hu⟩
  have h1 := hi 1 one_ne_zero
  have hP0 : ∀ u : 𝕜, P.pow u 0 = 1 := fun u => by simpa using K.pow_int u 0
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivHoldsUnderF_result
    (fun s => if s = "b" then 0 else if s = "d" then 0 else 1) 1 ?_ ?_ ?_
  · simp [rule25, CondF, DefinedF, evalF]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv' := hi v hv
    simp [rule25, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, h0, h1, hv, hv', hP0,
      K.pow_one]
  · simp [rule25, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, h0, h1, h3, hP0,
      K.pow_one]

/-- 8.8 #21 fails over `ℝ` at `b = d = 0` and the other metavariables `1`: the integrand is
defined, and the result divides by `b`. -/
theorem rule25_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule25.heads rule25 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule25.heads hsup
  exact rule25_fails (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (by simp) (h E hE)

/-- 8.8 #21 fails over `ℂ` at `b = d = 0` and the other metavariables `1`: the integrand is
defined, and the result divides by `b`. -/
theorem rule25_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule25.heads rule25 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule25.heads hsup
  exact rule25_fails (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (by simp [Heads.polyLogPlane]) (h E hE)

/-- RUBI 8.8 #22, strengthened: `b c p log F ≠ 0` is appended. -/
def rule26_nondegenerate : CRule where
  id := "integration.rubi_8_8_r22_nondegenerate"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))]))))]
  independent := ["e", "f", "m", "n", "d", "F", "c", "a", "b", "p"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app1 .ln (.var "F"))) (.int 0)]
  priority := 208039
  description := "RUBI 8.8 #22"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:22" "8 Special functions/8.8 Polylogarithm function.m#22"

/-- The heads `rule26_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule26_nondegenerate.heads : List OSR.HeadSem := rule26.heads

theorem rule26_nondegenerate_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule26_nondegenerate.conditions rule26_nondegenerate.body
      rule26_nondegenerate.result rule26_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule26_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "d" = d, env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, hF0, ⟨⟨hb, hc⟩, hp0⟩, hl⟩ := hcs
  obtain ⟨hm, ⟨hE, hp⟩, hD⟩ := hF
  have hu := K.ne_zero _ _ hm.self_of_nhds
  have hm' := hm.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_exp_pow (s := n) K A hF0 hp.self_of_nhds hD.self_of_nhds
  have H := (((K.hasDerivAt_affine hm.self_of_nhds).fun_mul hL).mul_const
    ((I.ln F)⁻¹ * (p⁻¹ * (c⁻¹ * b⁻¹)))).fun_add
    (hΦ.const_mul (-(f * m * ((I.ln F)⁻¹ * (p⁻¹ * (c⁻¹ * b⁻¹))))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one m hu]
  field_simp
  ring

theorem rule26_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule26_nondegenerate.heads rule26_nondegenerate .real :=
  ⟨polyLog_supported_real, fun E hE => rule26_nondegenerate_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule26_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule26_nondegenerate.heads rule26_nondegenerate .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule26_nondegenerate_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule26_fails [CharZero 𝕜] (K : PowerCalc I P) (lc : PolyLogCalc I L D) (h0 : (0 : 𝕜) ∈ D)
    (ho : I.lt 0 1) :
    ¬ AntiderivRecHoldsF I P "x" rule26.conditions rule26.body
      rule26.result rule26.integrals := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hi : ∀ u : 𝕜, u ≠ 0 → P.powDefined u 0 ∧ P.powDefined u 1 ∧ P.powDefined u (-1) :=
    fun u hu => ⟨by simpa using K.int_defined u 0 hu, K.defined_one hu, K.defined_neg_one hu⟩
  have h1 := hi 1 one_ne_zero
  have hP0 : ∀ u : 𝕜, P.pow u 0 = 1 := fun u => by simpa using K.pow_int u 0
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivRecHoldsF_result
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "f" then 0 else 1) 1 ?_ ?_ (fun Φ => ?_)
  · simp [rule26, CondF, DefinedF, evalF, ho]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv' := hi v hv
    simp [rule26, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, h0, h1, hv, hv', hP0,
      K.pow_one]
  · simp [rule26, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, h0, h1, h3, hP0,
      K.pow_one]

/-- 8.8 #22 fails over `ℝ` at `b = d = f = 0` and the other metavariables `1`: the integrand is
defined, and the result divides by `b`. -/
theorem rule26_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule26.heads rule26 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule26.heads hsup
  exact rule26_fails (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (by simp)
    (by simp [Interp.withExt, Interp.real]) (h E hE)

/-- 8.8 #22 fails over `ℂ` at `b = d = f = 0` and the other metavariables `1`: the integrand is
defined, and the result divides by `b`. -/
theorem rule26_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule26.heads rule26 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule26.heads hsup
  exact rule26_fails (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (by simp [Heads.polyLogPlane])
    (by simp [Interp.withExt, Interp.complex]) (h E hE)

/-- 8.8 #9 at `a = 0`, `p(x) = x`, and the other metavariables `1`: the integrand is `0`, and with
the antiderivative `1` of the residual integrand `0` the result is `-1/x`. -/
theorem rule10_fails (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P)
    (h0 : (0 : 𝕜) ∈ D) (hfn : ∀ v, I.ext.fn "p" [v] = v) (hfd : ∀ v, I.ext.fnDefined "p" [v])
    (ho : I.lt 0 1) {t : 𝕜} (ht : t ≠ 0)
    (hev : ∀ᶠ v in 𝓝 t, I.lnDefined v ∧ I.ln v ≠ 0 ∧ P.powDefined v v) :
    ¬ AntiderivRecHoldsF I P "x" rule10.conditions rule10.body
      rule10.result rule10.integrals := by
  intro h
  have H := (h (fun s => if s = "a" then 0 else 1) ?_ t ?_).2 (fun _ _ => 1) ?_
  · have H2 := H.2
    simp [rule10, evalF, evalArgsF, recEnv, lc.head, lc.zero, hfn, K.pow_neg_one] at H2
    have h3 := (hasDerivAt_inv ht).fun_neg.unique H2
    simp [ht] at h3
  · simp [rule10, CondF, DefinedF, evalF, ho]
  · filter_upwards [hev, isOpen_ne.mem_nhds ht] with v hv hv0
    have h1 := A.ne_zero _ _ hv.2.2
    simp [rule10, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.dom, hfn, hfd, hv, hv0, h0,
      K.pow_one, K.defined_one hv0, K.defined_one hv.2.1, K.defined_one h1]
  · simpa [rule10, evalF, evalArgsF, lc.head, lc.zero, hfn] using hasDerivAt_const t (1 : 𝕜)

/-- 8.8 #9 fails over `ℝ` at `a = 0`, `p(x) = x`, and the other metavariables `1`, near `x = 2`:
RUBI's rule has no `FreeQ` test for `p`, and its result treats `1/(p q)` as a constant.  The
integrand is `0`, and the result with the antiderivative `1` of the residual integrand `0` is
`-1/x`. -/
theorem rule10_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule10.heads rule10 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E₀, hE₀⟩ := admits_nonempty HeadSem.real rule10.heads hsup
  let E : Ext ℝ := { E₀ with fn := fun _ xs => xs.headD 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSem.real rule10.heads := hE₀
  refine rule10_fails (PowerCalc.realWith E) (PolyLogCalc.real hE) (PowerAlg.realWith E)
    (by simp) (fun _ => rfl) (fun _ => trivial)
    (by simp [Interp.withExt, Interp.real]) (t := 2) two_ne_zero ?_ (h E hE)
  filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with v hv
  exact ⟨lt_trans one_pos hv, (Real.log_pos hv).ne', Or.inl (lt_trans one_pos hv)⟩

/-- 8.8 #9 fails over `ℂ` at `a = 0`, `p(x) = x`, and the other metavariables `1`, near `x = 2`:
RUBI's rule has no `FreeQ` test for `p`, and its result treats `1/(p q)` as a constant.  The
integrand is `0`, and the result with the antiderivative `1` of the residual integrand `0` is
`-1/x`. -/
theorem rule10_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule10.heads rule10 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E₀, hE₀⟩ := admits_nonempty HeadSem.complex rule10.heads hsup
  let E : Ext ℂ := { E₀ with fn := fun _ xs => xs.headD 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSem.complex rule10.heads := hE₀
  refine rule10_fails (PowerCalc.complexWith E) (PolyLogCalc.complex hE) (PowerAlg.complexWith E)
    (by simp [Heads.polyLogPlane]) (fun _ => rfl) (fun _ => trivial)
    (by simp [Interp.withExt, Interp.complex]) (t := 2) two_ne_zero ?_ (h E hE)
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show (2 : ℂ) ∈ Complex.slitPlane by simp),
    isOpen_ne.mem_nhds (show (2 : ℂ) ≠ 1 by norm_num)] with v hv hv1
  refine ⟨Complex.slitPlane_ne_zero hv, fun h => hv1 ?_, Or.inl hv⟩
  rw [← Complex.exp_log (Complex.slitPlane_ne_zero hv)]
  exact (congrArg Complex.exp h).trans Complex.exp_zero

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ, Heads.polyLog], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ, Heads.polyLog], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S8_8
