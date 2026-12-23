module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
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
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_5.Lemmas
public import OSR.Rubi.C4.S4_5_10.Stated
public import OSR.Rubi.C4.S4_5_11.Stated
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_5_1_3.Stated
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Secant
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_1_2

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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

/-- integration.rubi_4_5_1_2_r23 with non-degeneracy conditions (numerically checked) -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_2_r23_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 13514
  description := "RUBI 4.5.1.2 #23"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:23" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#23"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule23_nondegenerate_real : rule23_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule23_nondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (rule23_nondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.var "m")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx12 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rule23_nondegenerate.conditions[0]!) (by simp [rule23_nondegenerate])
  norm_num [rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rule23_nondegenerate.conditions[1]!) (by simp [rule23_nondegenerate])
  norm_num [rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rule23_nondegenerate.conditions[2]!) (by simp [rule23_nondegenerate])
  norm_num [rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have guard4 := hcs (rule23_nondegenerate.conditions[4]!) (by simp [rule23_nondegenerate])
  norm_num [rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard4
  have intGuard1 : (m + n : ℤ) = 0 := by exact_mod_cast guard1
  have positive2 : 0 < m := by
    exact_mod_cast (show 0 < (m:ℝ) by linarith)
  have h0 := hF.self_of_nhds
  norm_num [rule23_nondegenerate, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule23_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
  all_goals try solve | grind -ring (splits := 5)
  have dom1 : (env "d" * (Fn.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power1_1 : (env "d" * (Fn.csc (env "e" + (env "f" * t))))^n = (env "d" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (Fn.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "d" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom1)
  have power1_2 : (env "d" * (Fn.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "d" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (Fn.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (TrigPower.shift (env "d" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "d" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) = W1
  by_cases boundaryCase : m = 1
  · have hnCase : n = -1 := by omega
    norm_num [boundaryCase, hnCase]
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner
  ·
    have dom0 : (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
    have power0_1 : (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^1 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^exponent)
        (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t))))) (m + (-2)) 1 dom0)
    have power0_2 : (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^2 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^exponent)
        (show m = (m + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t))))) (m + (-2)) 2 dom0)
    try simp only [power0_1, power0_2]
    generalize (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-2)) = W0
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_1_2_r7 with non-degeneracy conditions (numerically checked) -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_2_r7_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "m") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 13758
  description := "RUBI 4.5.1.2 #7"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:7" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#7"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule7_nondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (rule7_nondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "m") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  have guard0 := hcs (rule7_nondegenerate.conditions[0]!) (by simp [rule7_nondegenerate])
  norm_num [rule7_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard0
  have guard1 := hcs (rule7_nondegenerate.conditions[1]!) (by simp [rule7_nondegenerate])
  norm_num [rule7_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard1
  have guard3 := hcs (rule7_nondegenerate.conditions[3]!) (by simp [rule7_nondegenerate])
  norm_num [rule7_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard3
  have positive1 : 0 < m := by
    exact_mod_cast (show 0 < (m:ℝ) by linarith)
  have h0 := hF.self_of_nhds
  norm_num [rule7_nondegenerate, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule7_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9]
  all_goals try solve | grind -ring (splits := 5)
  by_cases boundaryCase : m = 1
  · norm_num [boundaryCase]
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner
  ·
    have dom0 : (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
    have power0_1 : (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^1 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^exponent)
        (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t))))) (m + (-2)) 1 dom0)
    have power0_2 : (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^2 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^exponent)
        (show m = (m + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t))))) (m + (-2)) 2 dom0)
    try simp only [power0_1, power0_2]
    generalize (env "a" + (env "b" * (Fn.csc (env "e" + (env "f" * t)))))^(m + (-2)) = W0
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_1_2_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_2_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))),
    ("I2", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))]
  independent := ["a", "b", "d", "e", "f", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 13757
  description := "RUBI 4.5.1.2 #1"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:1" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#1"

/-- integration.rubi_4_5_1_2_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_2_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 13563
  description := "RUBI 4.5.1.2 #2"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:2" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#2"

/-- integration.rubi_4_5_1_2_r3 with non-degeneracy conditions (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_2_r3_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 13356
  description := "RUBI 4.5.1.2 #3"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:3" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#3"

/-- integration.rubi_4_5_1_2_r4 with non-degeneracy conditions (numerically checked) -/
def rule4_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_2_r4_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 3)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 13512
  description := "RUBI 4.5.1.2 #4"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:4" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#4"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
    rule1_nondegenerate.result rule1_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkn] at h
  have en1 : intValue? (env "n" + 1) = some (n + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkn]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule1_nondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkn, Fn.csc] at h
    tauto
  have hs0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, Interp.real, hkn, Fn.csc, hd, hD w hw]
    · filter_upwards [hF] with w hw
      simp [Defined, eval, Interp.real, en1, Fn.csc, hd, hD w hw]
  · filter_upwards with w
    simp [rule1_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1")
        ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ n) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkn, Fn.csc]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (n + 1)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, en1, Fn.csc]
    have hfun : (fun w => eval Interp.real (recEnv env (rule1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule1_nondegenerate.result) =
        fun w => env "a" * Φ "I1" w + env "b" * (env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule1_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule1_nondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) *
          (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ n := by
      simp [rule1_nondegenerate, eval, Interp.real, hkn, Fn.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hK : env "d" * (Real.sin (env "e" + env "f" * t))⁻¹ ≠ 0 :=
      mul_ne_zero hd (inv_ne_zero hs0)
    rw [zpow_add_one₀ hK]
    generalize (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ n = P
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hK ⊢
    field_simp

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
    rule3_nondegenerate.result rule3_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule3_nondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
        env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0 := by
    intro w h
    simp [rule3_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Fn.csc] at h
    tauto
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, Interp.real, (hD w hw).1]
    · filter_upwards [hF] with w hw
      simp [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Fn.csc, (hD w hw).1, (hD w hw).2]
  · filter_upwards with w
    simp [rule3_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, Fn.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((Real.sin (env "e" + env "f" * t))⁻¹ *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, Toolkit.intValue_real_neg_one, Fn.csc]
    have hfun : (fun w => eval Interp.real (recEnv env (rule3_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule3_nondegenerate.result) =
        fun w => (env "b")⁻¹ * Φ "I1" w + -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule3_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule3_nondegenerate.body =
        ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 *
          (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rule3_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Fn.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    rw [show env "a" + env "b" * S⁻¹ = (env "a" * S + env "b") / S by field_simp] at hq0 ⊢
    have hq1 : env "a" * S + env "b" ≠ 0 := by
      intro h0; apply hq0; rw [h0, zero_div]
    generalize hE : env "a" * S + env "b" = D at hq1 ⊢
    field_simp
    rw [← hE]
    ring

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
    rule4_nondegenerate.result rule4_nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)) (by simp [rule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
  have hf : env "f" ≠ 0 := right_ne_zero_of_mul hW
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule4_nondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
        env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0 := by
    intro w h
    simp [rule4_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_three, Fn.csc] at h
    tauto
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Fn.csc, (hD w hw).1, (hD w hw).2]
  · filter_upwards [hF] with w hw
    simp [rule4_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hb, hf, (hD w hw).1]
  · simp only [rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Fn.csc]
    have hfun : (fun w => eval Interp.real (recEnv env (rule4_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule4_nondegenerate.result) =
        fun w => -Real.cot (env "e" + env "f" * w) * (env "b" * env "f")⁻¹ +
          -(env "a" * (env "b")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule4_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule4_nondegenerate.body =
        ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 3 *
          (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rule4_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_three, Fn.csc]
    rw [hfun, hEF]
    refine (((Toolkit.hasDerivAt_real_cot_linear hs0).neg.mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    rw [show env "a" + env "b" * S⁻¹ = (env "a" * S + env "b") / S by field_simp] at hq0 ⊢
    have hq1 : env "a" * S + env "b" ≠ 0 := by
      intro h0; apply hq0; rw [h0, zero_div]
    generalize hE : env "a" * S + env "b" = D at hq1 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hb : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_nondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "d" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two, Fn.csc] at h
    simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      have hs := (hD w hw).1
      simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero] at h
      simp [Defined, eval, Interp.real, em1, Fn.csc, hs]
      exact fun h' => (h (by omega)).1
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      have hs := (hD w hw).1
      simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero] at h
      simp [Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two, Fn.csc, hs]
      exact fun h' => (h h').1
  · filter_upwards with w
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m +
        1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, em1, Fn.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "a" ^ 2 + env "b" ^ 2 * ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, Toolkit.intValue_real_two, Fn.csc]
    have hfun : (fun w => eval Interp.real (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) =
        fun w => 2 * env "a" * env "b" * (env "d")⁻¹ * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule2_nondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 *
            (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m := by
      simp [rule2_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_two, Fn.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add hΦ2').congr_deriv ?_
    have e1 : (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hs0 := (hD t hF.self_of_nhds).1
    rw [e1]
    generalize (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = Q
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 ⊢
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4512r10` with the condition `f ≠ 0`. -/
def rule10_nondegenerate : CRule :=
  { rule10 with
    id := rule10.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #10: raising `m` by 1. -/
theorem rubi4512r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions
      rule10_nondegenerate.body
        rule10_nondegenerate.result
      rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, rule10, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, hi1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hbb.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m * (a + b * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real
  :=
  rubi4512r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF
  .complex :=
  rubi4512r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r25` with the condition `f ≠ 0`. -/
def rule25_nondegenerate : CRule :=
  { rule25 with
    id := rule25.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #25: raising `m` by 1. -/
theorem rubi4512r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule25_nondegenerate.conditions
      rule25_nondegenerate.body
        rule25_nondegenerate.result
      rule25_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule25_nondegenerate, rule25, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hbb.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hbd.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m * (a + b * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule25_nondegenerate_fractional_real : rule25_nondegenerate.HoldsF .real
  :=
  rubi4512r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule25_nondegenerate_fractional_complex : rule25_nondegenerate.HoldsF
  .complex :=
  rubi4512r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r11` with the condition `f ≠ 0`. -/
def rule11_nondegenerate : CRule :=
  { rule11 with
    id := rule11.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #11: raising `m` by 1. -/
theorem rubi4512r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions
      rule11_nondegenerate.body
        rule11_nondegenerate.result
      rule11_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule11_nondegenerate, rule11, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hbb.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m * (a + b * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real
  :=
  rubi4512r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF
  .complex :=
  rubi4512r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r13` with the condition `f ≠ 0`. -/
def rule13_nondegenerate : CRule :=
  { rule13 with
    id := rule13.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #13: raising `m` by 1. -/
theorem rubi4512r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body
        rule13_nondegenerate.result
      rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, rule13, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hbb.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m * (a + b * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real
  :=
  rubi4512r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF
  .complex :=
  rubi4512r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r24` with the condition `f ≠ 0`. -/
def rule24_nondegenerate : CRule :=
  { rule24 with
    id := rule24.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #24: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi4512r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions
      rule24_nondegenerate.body
        rule24_nondegenerate.result
      rule24_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule24_nondegenerate, rule24, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, ho1, hi1, hn1⟩ := hcs
  have hv2 : n = -m := by linear_combination he2
  subst hv2
  clear he2
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn Op1.csc (e + f * x)) (-m + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hbb.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * I.fn Op1.csc (e + f * t)) (-m + (-1)) = P.pow
    (d * I.fn Op1.csc (e + f * t)) (-m) / (d * I.fn Op1.csc (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbd0 (-m) (-m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m * (a + b * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (-m + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (-m) = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real
  :=
  rubi4512r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF
  .complex :=
  rubi4512r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_5_10.rule8
  _root_.OSR.Rubi.S4_5_1_2.rule50
  _root_.OSR.Rubi.S4_5_10.rule5
  _root_.OSR.Rubi.S4_5_10.rule7
  _root_.OSR.Rubi.S4_5_10.rule9_listRule9
  _root_.OSR.Rubi.S4_5_1_2.rule2
  _root_.OSR.Rubi.S4_5_1_2.rule23
  _root_.OSR.Rubi.S4_5_1_2.rule51_listRule50
  _root_.OSR.Rubi.S4_5_1_2.rule54
  _root_.OSR.Rubi.S4_5_1_4.rule3_listRule3
  _root_.OSR.Rubi.S4_5_10.rule6
  _root_.OSR.Rubi.S4_5_1_2.rule1
  _root_.OSR.Rubi.S4_5_1_2.rule53
  _root_.OSR.Rubi.S4_5_1_2.rule7
  _root_.OSR.Rubi.S4_5_11.rule17_x
  _root_.OSR.Rubi.S4_5_11.rule18
  _root_.OSR.Rubi.S4_5_1_2.rule26
  _root_.OSR.Rubi.S4_5_1_2.rule55
  _root_.OSR.Rubi.S4_5_1_2.rule56
  _root_.OSR.Rubi.S4_5_1_3.rule4
  _root_.OSR.Rubi.S4_5_1_1.rule10
  _root_.OSR.Rubi.S4_5_1_1.rule12
  _root_.OSR.Rubi.S4_5_1_1.rule17
  _root_.OSR.Rubi.S4_5_1_1.rule20
  _root_.OSR.Rubi.S4_5_1_3.rule5
  _root_.OSR.Rubi.S4_5_1_4.rule10
  _root_.OSR.Rubi.S4_5_1_2.rule36
  _root_.OSR.Rubi.S4_5_1_2.rule37
  _root_.OSR.Rubi.S4_5_1_2.rule75
  _root_.OSR.Rubi.S4_5_1_2.rule78
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.2 #1: splitting into two integrals. -/
theorem rubi4512r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body
      rule1_nondegenerate.result rule1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hb20
  grind

theorem rule1_nondegenerate_fractional_real : rule1_nondegenerate.HoldsF .real :=
  rubi4512r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule1_nondegenerate_fractional_complex : rule1_nondegenerate.HoldsF .complex :=
  rubi4512r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear

omit [CharZero 𝕜] in
/-- 4.5.1.2 #2: splitting into two integrals. -/
theorem rubi4512r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body
      rule2_nondegenerate.result rule2_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add h2).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hb20
  grind

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi4512r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi4512r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear

/-- 4.5.1.2 #7: lowering `m` by 1. -/
theorem rubi4512r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
      rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, -, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz2
    clear hn1 hn2 hb20
    grind
  · field_simp
    subst hz2
    clear hn1 hn2 hb20
    grind

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi4512r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi4512r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear

/-- 4.5.1.2 #23: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi4512r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions
      rule23_nondegenerate.body
      rule23_nondegenerate.result rule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule23_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, he2, -, -, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2m.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz2 hz4
    clear hn1 hn2 hg1 hb20 hb40
    grind
  · field_simp
    subst hz2 hz4
    clear hn1 hn2 hg1 hb20 hb40
    grind

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
  rubi4512r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
  rubi4512r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_listRule3_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3_listRule3.conditions rule3_listRule3.body
        rule3_listRule3.result rule3_listRule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3_listRule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  refine ⟨⟨H5, H5, H5, H6⟩, ⟨H3, H3⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule3_listRule3_fractional_real : rule3_listRule3.HoldsF .real :=
    rule3_listRule3_linear Laws.real

theorem rule3_listRule3_fractional_complex : rule3_listRule3.HoldsF .complex :=
    rule3_listRule3_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_listRule4_reduction [CharZero 𝕜] (L : Laws I P) :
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
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  refine ⟨⟨H5, H5, H6⟩, ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H4)), mul_ne_zero (H3) (H1)⟩, H3⟩,
      fun _ => FnDeriv.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H4)) rfl⟩, ?_⟩
  refine eq_of_relation ((1) / b) (L.fn.cot_sq_csc (L.fn.csc_ne _ H4)) ?_
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.fn .cot (e + f * x) = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule4_listRule4_fractional_real : rule4_listRule4.HoldsF .real :=
    rule4_listRule4_reduction Laws.real

theorem rule4_listRule4_fractional_complex : rule4_listRule4.HoldsF .complex :=
    rule4_listRule4_reduction Laws.complex

theorem rule17_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule17.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rule17.body)
      rule17.result rule17.integrals := by
  refine L.reduction (derivative% rule17) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1
      (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : f * (2 * ((k1 : 𝕜) / 2) + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * ((k1 : 𝕜) / 2) + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 =
        ((k1 : 𝕜) - 1) * f * I.root (a + b * I.fn .csc (e + f * x)) 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (hn1) (H3)) ((L.root_ne H8 H6))
  have hn3 : b * (2 * ((k1 : 𝕜) / 2) + -1 * 1) ≠ 0 := by
    rw [show b * (2 * ((k1 : 𝕜) / 2) + -1 * 1) = ((k1 : 𝕜) - 1) * b by (field_simp <;> ring)]
    exact mul_ne_zero (hn1) (H2)
  refine ⟨⟨⟨H9, H8⟩, H9, hp1.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H5)), H9, hp1.1⟩, ⟨H9, H8⟩,
      hn2⟩, hn3⟩, ⟨fun _ => FnDeriv.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H5)) rfl,
      fun _ => FnDeriv.csc L.fn H9 rfl⟩, fun _ => FnDeriv.csc L.fn H9 rfl, fun _ => H6⟩, ?_⟩
  refine eq_of_relation ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * b * (a *
      (k1 : 𝕜) + b * I.fn .csc (e + f * x) * (k1 : 𝕜) - b * I.fn .csc (e + f * x))) /
      (((k1 : 𝕜) - 1) * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_csc (L.fn.csc_ne _ H5)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_relation ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (a *
      (k1 : 𝕜) - 2 * a - b * I.fn .csc (e + f * x) * (k1 : 𝕜) + b * I.fn .csc (e + f * x))) /
      (((k1 : 𝕜) - 1) * b * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc
      (e + f * x)) 2)) hs1 ?_
  refine eq_of_relation ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (a *
      (k1 : 𝕜) - 2 * a + b * I.fn .csc (e + f * x) * (k1 : 𝕜) - 3 * b * I.fn .csc (e + f * x))) /
      (((k1 : 𝕜) - 1) * b * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H5)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne H8 H6)
  have hn4 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (k1 : 𝕜) - 1 = 2 * ((k1 : 𝕜) / 2) + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by
      simp [Supported, rule17.heads], fun E _ => ⟨excludedIsolatedF_cosecant_sum
        (FunCalc.realWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rule17_reduction (Laws.realWith E) (.realWith E)).away_one _)⟩⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by
      simp [Supported, rule17.heads], fun E _ => ⟨excludedIsolatedF_cosecant_sum
        (FunCalc.complexWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rule17_reduction (Laws.complexWith E) (.complexWith E)).away_one _)⟩⟩

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rule19.body)
      rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => H5 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp <;> ring), h, zero_mul])
  have hn2 : f * ((k1 : 𝕜) / 2) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2) * I.root (a + b * I.fn .csc (e + f * x)) 2 = (f * (k1 : 𝕜) * I.root
        (a + b * I.fn .csc (e + f * x)) 2) / (2) by
        (generalize I.root (a + b * I.fn .csc (e + f * x)) 2 = X3 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H3) (hn1)) ((L.root_ne H9 H7))) (by norm_num)
  refine ⟨⟨⟨H10, H9⟩, H10, hp2.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H10, H11⟩, ⟨H10, H9⟩,
      hn2⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H5)⟩,
      ⟨fun _ => FnDeriv.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FnDeriv.csc L.fn H10 rfl⟩, fun _ => FnDeriv.csc L.fn H10 rfl, fun _ => H7⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * a * (a *
      (k1 : 𝕜) + 2 * a + b * I.fn .csc (e + f * x) * (k1 : 𝕜) + b * I.fn .csc (e + f * x)))) /
      ((k1 : 𝕜) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_csc (L.fn.csc_ne _ H6)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_relation ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (a * I.fn .csc
      (e + f * x) * (k1 : 𝕜) + a * I.fn .csc (e + f * x) - b * (k1 : 𝕜))) / (b * (k1 : 𝕜) * I.root
      (a + b * I.fn .csc (e + f * x)) 2)) hs1 ?_
  refine eq_of_relation ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.fn .csc
      (e + f * x) * (a * (k1 : 𝕜) + a + b * I.fn .csc (e + f * x) * (k1 : 𝕜))) / (b *
      (k1 : 𝕜) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne H9 H7)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by
      simp [Supported, rule19.heads], fun E _ => ⟨excludedIsolatedF_cosecant_sum
        (FunCalc.realWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rule19_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by
      simp [Supported, rule19.heads], fun E _ => ⟨excludedIsolatedF_cosecant_sum
        (FunCalc.complexWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rule19_reduction (Laws.complexWith E)).away_one _)⟩⟩

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rule6.body)
      rule6.result rule6.integrals := by
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7, H8⟩ := hF
  have hn1 : f * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root (a + b * I.fn .csc
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (H1) ((L.root_ne H8 H5))
  refine ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H4)), ⟨H7, H8⟩, hn1⟩, fun _ => FnDeriv.cot L.fn
      (L.fn.cot_of _ (L.fn.csc_ne _ H4)) rfl, fun _ => FnDeriv.csc L.fn H7 rfl, fun _ => H5⟩, ?_⟩
  refine eq_of_relation ((b * (2 * a + b * I.fn .csc (e + f * x))) / (I.root (a + b * I.fn .csc
      (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_csc (L.fn.csc_ne _ H4)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_relation ((-I.fn .csc (e + f * x)) / I.root (a + b * I.fn .csc (e + f * x)) 2) hs1 ?_
  refine eq_of_relation ((-I.fn .csc (e + f * x)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne H8 H5)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by
      simp [Supported, rule6.heads], fun E _ => ⟨excludedIsolatedF_cosecant_sum
        (FunCalc.realWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rule6_reduction (Laws.realWith E)).away_one _).noIntegrals⟩⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by
      simp [Supported, rule6.heads], fun E _ => ⟨excludedIsolatedF_cosecant_sum
        (FunCalc.complexWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rule6_reduction (Laws.complexWith E)).away_one _).noIntegrals⟩⟩

theorem rule8_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8_source.conditions rule8_source.body rule8_source.result
        rule8_source.integrals := by
  refine L.reduction (derivative% rule8_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hn1 : f * (b + a * I.fn .csc (e + f * x)) ≠ 0 := by
    rw [show f * (b + a * I.fn .csc (e + f * x)) = f * (a * I.fn .csc (e + f * x) + b) by ring]
    exact mul_ne_zero (H1) ((fun h => mul_ne_zero H2 H6 (by
        linear_combination (1) * b * h + 1 * hq1)))
  refine ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H4)), H5, hn1⟩, fun _ => FnDeriv.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H4)) rfl, fun _ => FnDeriv.csc L.fn H5 rfl⟩, ?_⟩
  refine eq_of_relation ((b) / (a * I.fn .csc (e + f * x) + b) ^ 2) (L.fn.cot_sq_csc
      (L.fn.csc_ne _ H4)) ?_
  refine eq_of_relation ((-(I.fn .csc (e + f * x) * (I.fn .csc (e + f * x) - 1) * (I.fn .csc
      (e + f * x) + 1))) / ((a + b * I.fn .csc (e + f * x)) * (a * I.fn .csc
      (e + f * x) + b) ^ 2)) hq1 ?_
  have hn2 : b + a * I.fn .csc (e + f * x) ≠ 0 := fun h => (fun h => mul_ne_zero H2 H6
      (by linear_combination (1) * b * h + 1 * hq1))
    (show a * I.fn .csc (e + f * x) + b = 0 by linear_combination h)
  rw [show a * I.fn .csc (e + f * x) + b = b + a * I.fn .csc (e + f * x) by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.fn .cot (e + f * x) = X2 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule8_source_fractional_real : rule8_source.HoldsF .real :=
    (rule8_source_reduction Laws.real).noIntegrals

theorem rule8_source_fractional_complex : rule8_source.HoldsF .complex :=
    (rule8_source_reduction Laws.complex).noIntegrals

theorem rule18_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18_source.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rule18_source.body)
      rule18_source.result rule18_source.integrals := by
  refine L.reduction (derivative% rule18_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hn1 := L.of_root_ne H10 H11
  have hn2 : f * I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
      (e + f * x)) 2 ≠ 0 := by
    rw [show f * I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
        (e + f * x)) 2 = f * I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne H8 H6))) (H11)
  refine ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H5)), ⟨⟨H9, H8⟩, H9, H10⟩, hn2⟩,
      fun _ => FnDeriv.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H5)) rfl,
      ⟨fun _ => FnDeriv.csc L.fn H9 rfl, fun _ => H6⟩, fun _ => FnDeriv.csc L.fn H9 rfl,
      fun _ => hn1⟩, ?_⟩
  refine eq_of_relation ((a ^ 2) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root
      (d * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_csc
      (L.fn.csc_ne _ H5)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_relation ((-1) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
      (e + f * x)) 2)) hs1 ?_
  refine eq_of_relation ((I.fn .csc (e + f * x) ^ 2) / (I.root (a + b * I.fn .csc
      (e + f * x)) 2 * I.root (d * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc
      (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H5)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne H8 H6)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule18_source_v2fractional_real : CRule.HoldsFX rule18_source.heads rule18_source .real :=
  ⟨by
      simp [Supported, rule18_source.heads], fun E _ => ⟨excludedIsolatedF_cosecant_sum
        (FunCalc.realWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rule18_source_reduction (Laws.realWith E)).away_one _).noIntegrals⟩⟩

theorem rule18_source_v2fractional_complex : CRule.HoldsFX rule18_source.heads rule18_source
    .complex :=
  ⟨by
      simp [Supported, rule18_source.heads], fun E _ => ⟨excludedIsolatedF_cosecant_sum
        (FunCalc.complexWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rule18_source_reduction (Laws.complexWith E)).away_one _).noIntegrals⟩⟩

end

end OSR.Rubi.S4_5_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_5_1_2.rule1_fractional_complex : OSR.Rubi.S4_5_1_2.rule1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule1, OSR.Rubi.S4_5_1_2.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule1_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule1_fractional_real : OSR.Rubi.S4_5_1_2.rule1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule1, OSR.Rubi.S4_5_1_2.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule1_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule1_real : OSR.Rubi.S4_5_1_2.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule1, OSR.Rubi.S4_5_1_2.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule1_nondegenerate_real

theorem OSR.Rubi.S4_5_1_2.rule10_fractional_complex : OSR.Rubi.S4_5_1_2.rule10.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule10_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule10, OSR.Rubi.S4_5_1_2.rule10_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule10_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule10_fractional_real : OSR.Rubi.S4_5_1_2.rule10.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule10_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule10, OSR.Rubi.S4_5_1_2.rule10_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule10_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule11_fractional_complex : OSR.Rubi.S4_5_1_2.rule11.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule11, OSR.Rubi.S4_5_1_2.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule11_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule11_fractional_real : OSR.Rubi.S4_5_1_2.rule11.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule11, OSR.Rubi.S4_5_1_2.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule11_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule13_fractional_complex : OSR.Rubi.S4_5_1_2.rule13.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule13, OSR.Rubi.S4_5_1_2.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule13_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule13_fractional_real : OSR.Rubi.S4_5_1_2.rule13.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule13, OSR.Rubi.S4_5_1_2.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule13_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule2_fractional_complex : OSR.Rubi.S4_5_1_2.rule2.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule2, OSR.Rubi.S4_5_1_2.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule2_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule2_fractional_real : OSR.Rubi.S4_5_1_2.rule2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule2, OSR.Rubi.S4_5_1_2.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule2_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule2_real : OSR.Rubi.S4_5_1_2.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule2, OSR.Rubi.S4_5_1_2.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule2_nondegenerate_real

theorem OSR.Rubi.S4_5_1_2.rule23_fractional_complex : OSR.Rubi.S4_5_1_2.rule23.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule23, OSR.Rubi.S4_5_1_2.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h1 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_1_2.rule23_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule23_fractional_real : OSR.Rubi.S4_5_1_2.rule23.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule23, OSR.Rubi.S4_5_1_2.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h1 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule23_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule23_real : OSR.Rubi.S4_5_1_2.rule23.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule23, OSR.Rubi.S4_5_1_2.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h1 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule23])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule23_nondegenerate_real

theorem OSR.Rubi.S4_5_1_2.rule24_fractional_complex : OSR.Rubi.S4_5_1_2.rule24.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule24, OSR.Rubi.S4_5_1_2.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule24_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule24_fractional_real : OSR.Rubi.S4_5_1_2.rule24.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule24, OSR.Rubi.S4_5_1_2.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule24_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule25_fractional_complex : OSR.Rubi.S4_5_1_2.rule25.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule25_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule25, OSR.Rubi.S4_5_1_2.rule25_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule25_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule25_fractional_real : OSR.Rubi.S4_5_1_2.rule25.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule25_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule25, OSR.Rubi.S4_5_1_2.rule25_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule25_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule3_listRule3_real : OSR.Rubi.S4_5_1_2.rule3_listRule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule3_listRule3, OSR.Rubi.S4_5_1_2.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule3_nondegenerate_real

theorem OSR.Rubi.S4_5_1_2.rule4_listRule4_real : OSR.Rubi.S4_5_1_2.rule4_listRule4.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule4_listRule4, OSR.Rubi.S4_5_1_2.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule4_listRule4])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule4_listRule4])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule4_nondegenerate_real

theorem OSR.Rubi.S4_5_1_2.rule7_fractional_complex : OSR.Rubi.S4_5_1_2.rule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule7, OSR.Rubi.S4_5_1_2.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_1_2.rule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule7_fractional_real : OSR.Rubi.S4_5_1_2.rule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule7, OSR.Rubi.S4_5_1_2.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule7_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule7_real : OSR.Rubi.S4_5_1_2.rule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule7, OSR.Rubi.S4_5_1_2.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule7_nondegenerate_real
