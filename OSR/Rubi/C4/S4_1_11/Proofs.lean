module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_11.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_11

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_11_r13_x with non-degeneracy conditions (numerically checked) -/
def rule13_xNondegenerate : CRule where
  id := "integration.rubi_4_1_11_r13_x_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18340
  description := "RUBI 4.1.11 #13"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:13" "4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin.m#13"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule13_xNondegenerate_real : rule13_xNondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule13_xNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (rule13_xNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule13_xNondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule13_xNondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule13_xNondegenerate, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have idx0 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx7 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx8 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  have guard1 := hcs (rule13_xNondegenerate.conditions[1]!) (by simp [rule13_xNondegenerate])
  norm_num [rule13_xNondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard1
  have bound1 : p < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rule13_xNondegenerate.conditions[2]!) (by simp [rule13_xNondegenerate])
  norm_num [rule13_xNondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard2
  have guard4 := hcs (rule13_xNondegenerate.conditions[4]!) (by simp [rule13_xNondegenerate])
  norm_num [rule13_xNondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard4
  have hmrel : m = n + -1 := by exact_mod_cast guard2
  have h0 := hF.self_of_nhds
  norm_num [rule13_xNondegenerate, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule13_xNondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13]
  all_goals try solve | grind -ring (splits := 5)
  simp only [mul_zpow, hmrel] 
  field_simp [*]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_11_r14 with non-degeneracy conditions (numerically checked) -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_4_1_11_r14_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18330
  description := "RUBI 4.1.11 #14"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:14" "4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin.m#14"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule14_nondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (rule14_nondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule14_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule14_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule14_nondegenerate, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have idx0 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx7 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx8 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  have guard1 := hcs (rule14_nondegenerate.conditions[1]!) (by simp [rule14_nondegenerate])
  norm_num [rule14_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard1
  have bound1 : p < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rule14_nondegenerate.conditions[2]!) (by simp [rule14_nondegenerate])
  norm_num [rule14_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard2
  have guard4 := hcs (rule14_nondegenerate.conditions[4]!) (by simp [rule14_nondegenerate])
  norm_num [rule14_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard4
  have hmrel : m = n + -1 := by exact_mod_cast guard2
  have h0 := hF.self_of_nhds
  norm_num [rule14_nondegenerate, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule14_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13]
  all_goals try solve | grind -ring (splits := 5)
  simp only [mul_zpow, hmrel] 
  field_simp [*]
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem binomPowSin_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rule7])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7, Defined, eval, hkp] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "n" * env "p") = some (n * p) :=
    (I.toInt?_eq _ _).2 (by rw [hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule7.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rule7, Defined, eval, hkn, hkp] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [rule7, Defined]
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule7.integrals.map (·.1)) Φ "x" w)
        rule7.result) = Φ "I1" := by
      funext w
      simp [rule7, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rule7, eval, hnp, hmn, hkn, hkp]
    rw [Toolkit.binom_core_inv t _ _ n p ht0]
    exact Or.inl rfl

theorem rule7_real : rule7.Holds .real := binomPowSin_holds Interp.real Interp.real_lt_rat

theorem rule7_complex : rule7.Holds .complex := binomPowSin_holds Interp.complex Interp.complex_lt_rat

theorem binomPowCos_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rule8])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8, Defined, eval, hkp] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "n" * env "p") = some (n * p) :=
    (I.toInt?_eq _ _).2 (by rw [hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule8.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rule8, Defined, eval, hkn, hkp] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [rule8, Defined]
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule8.integrals.map (·.1)) Φ "x" w)
        rule8.result) = Φ "I1" := by
      funext w
      simp [rule8, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rule8, eval, hnp, hmn, hkn, hkp]
    rw [Toolkit.binom_core_inv t _ _ n p ht0]
    exact Or.inl rfl

theorem rule8_real : rule8.Holds .real := binomPowCos_holds Interp.real Interp.real_lt_rat

theorem rule8_complex : rule8.Holds .complex := binomPowCos_holds Interp.complex Interp.complex_lt_rat

theorem monoBinomPowSin_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rule19])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19, Defined, eval, hkp] at h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19, Defined, eval, hkm] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "m" + env "n" * env "p") = some (m + n * p) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkm, hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule19.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rule19, Defined, eval, hkn, hkp, hkm] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule19, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [rule19, Defined]
  · simp only [rule19, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule19.integrals.map (·.1)) Φ "x" w)
        rule19.result) = Φ "I1" := by
      funext w
      simp [rule19, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rule19, eval, hnp, hmn, hkn, hkp, hkm]
    rw [zpow_add₀ ht0, mul_assoc (t ^ m), Toolkit.binom_core_inv t _ _ n p ht0]
    exact Or.inl rfl

theorem rule19_real : rule19.Holds .real := monoBinomPowSin_holds Interp.real Interp.real_lt_rat

theorem rule19_complex : rule19.Holds .complex := monoBinomPowSin_holds Interp.complex Interp.complex_lt_rat

theorem monoBinomPowCos_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rule20])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20, Defined, eval, hkp] at h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20, Defined, eval, hkm] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "m" + env "n" * env "p") = some (m + n * p) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkm, hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule20.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rule20, Defined, eval, hkn, hkp, hkm] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule20, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [rule20, Defined]
  · simp only [rule20, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule20.integrals.map (·.1)) Φ "x" w)
        rule20.result) = Φ "I1" := by
      funext w
      simp [rule20, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rule20, eval, hnp, hmn, hkn, hkp, hkm]
    rw [zpow_add₀ ht0, mul_assoc (t ^ m), Toolkit.binom_core_inv t _ _ n p ht0]
    exact Or.inl rfl

theorem rule20_real : rule20.Holds .real := monoBinomPowCos_holds Interp.real Interp.real_lt_rat

theorem rule20_complex : rule20.Holds .complex := monoBinomPowCos_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.11 #2: rewriting as another integral. -/
theorem rubi4111r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rubi4111r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rubi4111r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #5: rewriting as another integral. -/
theorem rubi4111r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rubi4111r5_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rubi4111r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #6: rewriting as another integral. -/
theorem rubi4111r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      rule6.body rule6.result
      rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rule6_fractional_real : rule6.HoldsF .real :=
  rubi4111r6_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  rubi4111r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #9: rewriting as the same integral. -/
theorem rubi4111r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions
      rule9.body rule9.result
      rule9.integrals := by
  intro env _ t hF
  simp [rule9, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule9_fractional_real : rule9.HoldsF .real :=
  rubi4111r9_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  rubi4111r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #10: rewriting as the same integral. -/
theorem rubi4111r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions
      rule10.body rule10.result
      rule10.integrals := by
  intro env _ t hF
  simp [rule10, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule10_fractional_real : rule10.HoldsF .real :=
  rubi4111r10_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  rubi4111r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #11: rewriting as another integral. -/
theorem rubi4111r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule11.conditions
      rule11.body rule11.result
      rule11.integrals := by
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rule11_fractional_real : rule11.HoldsF .real :=
  rubi4111r11_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule11_fractional_complex : rule11.HoldsF .complex :=
  rubi4111r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #12: rewriting as another integral. -/
theorem rubi4111r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body rule12.result
      rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rule12_fractional_real : rule12.HoldsF .real :=
  rubi4111r12_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  rubi4111r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #17: rewriting as another integral. -/
theorem rubi4111r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body rule17.result
      rule17.integrals := by
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rule17_fractional_real : rule17.HoldsF .real :=
  rubi4111r17_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  rubi4111r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #18: rewriting as another integral. -/
theorem rubi4111r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule18.conditions
      rule18.body rule18.result
      rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rule18_fractional_real : rule18.HoldsF .real :=
  rubi4111r18_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  rubi4111r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #21: rewriting as the same integral. -/
theorem rubi4111r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions
      rule21.body rule21.result
      rule21.integrals := by
  intro env _ t hF
  simp [rule21, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule21_fractional_real : rule21.HoldsF .real :=
  rubi4111r21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  rubi4111r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #22: rewriting as the same integral. -/
theorem rubi4111r22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions
      rule22.body rule22.result
      rule22.integrals := by
  intro env _ t hF
  simp [rule22, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule22_fractional_real : rule22.HoldsF .real :=
  rubi4111r22_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  rubi4111r22_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.11 #13: raising `p` by 1. -/
theorem rubi4111r13xNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule13_xNondegenerate.conditions
      rule13_xNondegenerate.body rule13_xNondegenerate.result
      rule13_xNondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_xNondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, hl1, he1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, n + (-1) = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t (n + (-1)) hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (chain (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow t (n + (-1)) = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule13_xNondegenerate_fractional_real : rule13_xNondegenerate.HoldsF .real :=
  rubi4111r13xNondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule13_xNondegenerate_fractional_complex : rule13_xNondegenerate.HoldsF .complex :=
  rubi4111r13xNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 4.1.11 #14: raising `p` by 1. -/
theorem rubi4111r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions
      rule14_nondegenerate.body rule14_nondegenerate.result
      rule14_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule14_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, hl1, he1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, n + (-1) = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t (n + (-1)) hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow t (n + (-1)) = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
  rubi4111r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF .complex :=
  rubi4111r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.reduction (derivative% rule3) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹ * x) (1 - k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 2 (by decide) Ho2 Ho2
      (by push_cast; linear_combination h)
  have hn3 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) (hn3)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.sin (c + d * x) = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_reduction Laws.real .real

theorem rule3_fractional_complex : rule3.HoldsF .complex := rule3_reduction Laws.complex .complex

theorem rule3_listRule3_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule3_listRule3.conditions rule3_listRule3.body
        rule3_listRule3.result rule3_listRule3.integrals := by
  refine L.reduction (derivative% rule3_listRule3) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3_listRule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹ * x) (1 - k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 2 (by decide) Ho2 Ho2
      (by push_cast; linear_combination h)
  have hn3 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) (hn3)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.sin (c + d * x) = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule3_listRule3_fractional_real : rule3_listRule3.HoldsF .real :=
    rule3_listRule3_reduction Laws.real .real

theorem rule3_listRule3_fractional_complex : rule3_listRule3.HoldsF .complex :=
    rule3_listRule3_reduction Laws.complex .complex

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹ * x) (1 - k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 2 (by decide) Ho2 Ho2
      (by push_cast; linear_combination h)
  have hn3 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) (hn3)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.cos (c + d * x) = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_reduction Laws.real .real

theorem rule4_fractional_complex : rule4.HoldsF .complex := rule4_reduction Laws.complex .complex

theorem rule4_listRule4_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule4_listRule4.conditions rule4_listRule4.body
        rule4_listRule4.result rule4_listRule4.integrals := by
  refine L.reduction (derivative% rule4_listRule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4_listRule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹ * x) (1 - k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 2 (by decide) Ho2 Ho2
      (by push_cast; linear_combination h)
  have hn3 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) (hn3)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.cos (c + d * x) = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule4_listRule4_fractional_real : rule4_listRule4.HoldsF .real :=
    rule4_listRule4_reduction Laws.real .real

theorem rule4_listRule4_fractional_complex : rule4_listRule4.HoldsF .complex :=
    rule4_listRule4_reduction Laws.complex .complex

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, Ho2, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹ * x)) 1
      (1 - k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m * (x ^ k2)⁻¹) 1
      (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn3⟩, hn3⟩, hn3⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize I.cos (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule15_fractional_real : rule15.HoldsF .real := rule15_reduction Laws.real .real

theorem rule15_fractional_complex : rule15.HoldsF .complex := rule15_reduction Laws.complex .complex

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, Ho2, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹ * x)) 1
      (1 - k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m * (x ^ k2)⁻¹) 1
      (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn3⟩, hn3⟩, hn3⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize I.sin (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_reduction Laws.real .real

theorem rule16_fractional_complex : rule16.HoldsF .complex := rule16_reduction Laws.complex .complex

theorem rule1_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  simp only [hp1.2, and_true]
  refine ⟨⟨H5, hp1.1⟩, ?_⟩
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_linear Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule19_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k, rfl⟩, -, ⟨j, rfl⟩, -⟩ := hc
  obtain ⟨h1, -, h2⟩ := hF
  have hx := L.pow.ne_zero _ _ h1
  have h3 := L.pow.ne_zero _ _ h2
  have e1 : (-(j : 𝕜)) = ((-j : ℤ) : 𝕜) := by push_cast; rfl
  have e2 : m + (j : 𝕜) * k = m + ((j * k : ℤ) : 𝕜) := by push_cast; rfl
  simp only [e1, e2, L.pow.pow_int, L.pow.pow_add_int _ _ _ hx] at h3 ⊢
  have hj := zpow_ne_zero j hx
  have e3 : a + b * x ^ j = x ^ j * (b + a * x ^ (-j)) := by rw [zpow_neg]; field_simp; ring
  rw [e3] at h3 ⊢
  refine ⟨⟨L.pow.shift_defined _ _ _ h1, L.pow.int_defined _ _ hx, L.pow.int_defined _ _
      (right_ne_zero_of_mul h3)⟩, ?_⟩
  rw [mul_zpow, zpow_mul]
  exact .inl (by ring)

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_linear Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_linear Laws.complex

theorem rule20_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule20, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k, rfl⟩, -, ⟨j, rfl⟩, -⟩ := hc
  obtain ⟨h1, -, h2⟩ := hF
  have hx := L.pow.ne_zero _ _ h1
  have h3 := L.pow.ne_zero _ _ h2
  have e1 : (-(j : 𝕜)) = ((-j : ℤ) : 𝕜) := by push_cast; rfl
  have e2 : m + (j : 𝕜) * k = m + ((j * k : ℤ) : 𝕜) := by push_cast; rfl
  simp only [e1, e2, L.pow.pow_int, L.pow.pow_add_int _ _ _ hx] at h3 ⊢
  have hj := zpow_ne_zero j hx
  have e3 : a + b * x ^ j = x ^ j * (b + a * x ^ (-j)) := by rw [zpow_neg]; field_simp; ring
  rw [e3] at h3 ⊢
  refine ⟨⟨L.pow.shift_defined _ _ _ h1, L.pow.int_defined _ _ hx, L.pow.int_defined _ _
      (right_ne_zero_of_mul h3)⟩, ?_⟩
  rw [mul_zpow, zpow_mul]
  exact .inl (by ring)

theorem rule20_fractional_real : rule20.HoldsF .real := rule20_linear Laws.real

theorem rule20_fractional_complex : rule20.HoldsF .complex := rule20_linear Laws.complex

end

end OSR.Rubi.S4_1_11

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_11.rule13_x_fractional_complex : OSR.Rubi.S4_1_11.rule13_x.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_11.rule13_xNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_11.rule13_x, OSR.Rubi.S4_1_11.rule13_xNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_11.rule13_xNondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_11.rule13_x_fractional_real : OSR.Rubi.S4_1_11.rule13_x.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_11.rule13_xNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_11.rule13_x, OSR.Rubi.S4_1_11.rule13_xNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_11.rule13_xNondegenerate_fractional_real

theorem OSR.Rubi.S4_1_11.rule13_x_real : OSR.Rubi.S4_1_11.rule13_x.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_11.rule13_xNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_11.rule13_x, OSR.Rubi.S4_1_11.rule13_xNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule13_x])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_11.rule13_xNondegenerate_real

theorem OSR.Rubi.S4_1_11.rule14_fractional_complex : OSR.Rubi.S4_1_11.rule14.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_11.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_11.rule14, OSR.Rubi.S4_1_11.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_11.rule14_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_11.rule14_fractional_real : OSR.Rubi.S4_1_11.rule14.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_11.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_11.rule14, OSR.Rubi.S4_1_11.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_11.rule14_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_11.rule14_real : OSR.Rubi.S4_1_11.rule14.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_11.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_11.rule14, OSR.Rubi.S4_1_11.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule14])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_11.rule14])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_11.rule14_nondegenerate_real
