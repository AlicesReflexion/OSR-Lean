module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_7_9.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MiscellaneousTrigonometric
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_9

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_9_r49 with non-degeneracy conditions (numerically checked) -/
def rule49_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r49_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:49"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19042
  description := "RUBI 4.7.9 #49"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:49" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#49"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule49_nondegenerate_real : rule49_nondegenerate.Holds .real := by
  apply chain rule49_nondegenerate.body (rule49_nondegenerate.integrals[0]!).2 (rule49_nondegenerate.substs[0]!).2
    (coefficient rule49_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rule49_nondegenerate.conditions[0]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  rnorm [rule49_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g0
  have g1 := hc _ (show rule49_nondegenerate.conditions[1]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  rnorm [rule49_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g1
  have g2 := hc _ (show rule49_nondegenerate.conditions[2]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  rnorm [rule49_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g2
  have g3 := hc _ (show rule49_nondegenerate.conditions[3]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  rnorm [rule49_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rule49_nondegenerate, FinalSubst.coefficient, Defined, eval, Interp.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.sin (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_9_r50 with non-degeneracy conditions (numerically checked) -/
def rule50_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r50_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:50"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19683
  description := "RUBI 4.7.9 #50"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:50" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#50"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule50_nondegenerate_real : rule50_nondegenerate.Holds .real := by
  apply chain rule50_nondegenerate.body (rule50_nondegenerate.integrals[0]!).2 (rule50_nondegenerate.substs[0]!).2
    (coefficient rule50_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rule50_nondegenerate.conditions[0]! ∈ rule50_nondegenerate.conditions by simp [rule50_nondegenerate])
  rnorm [rule50_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g0
  have g1 := hc _ (show rule50_nondegenerate.conditions[1]! ∈ rule50_nondegenerate.conditions by simp [rule50_nondegenerate])
  rnorm [rule50_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g1
  have g2 := hc _ (show rule50_nondegenerate.conditions[2]! ∈ rule50_nondegenerate.conditions by simp [rule50_nondegenerate])
  rnorm [rule50_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g2
  have g3 := hc _ (show rule50_nondegenerate.conditions[3]! ∈ rule50_nondegenerate.conditions by simp [rule50_nondegenerate])
  rnorm [rule50_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rule50_nondegenerate, FinalSubst.coefficient, Defined, eval, Interp.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.cos (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_9_r32 with non-degeneracy conditions (numerically checked) -/
def rule32_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r32_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9528
  description := "RUBI 4.7.9 #32"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:32" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#32"

/-- integration.rubi_4_7_9_r47 with non-degeneracy conditions (numerically checked) -/
def rule47_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r47_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:47"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19361
  description := "RUBI 4.7.9 #47"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:47" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#47"

/-- integration.rubi_4_7_9_r48 with non-degeneracy conditions (numerically checked) -/
def rule48_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r48_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:48"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19105
  description := "RUBI 4.7.9 #48"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:48" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#48"

/-- rubi_4_7_9_r26 with NeQ[b, 0] (numerically checked) -/
def rule26_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r26_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9015
  description := "rubi_4_7_9_r26 with NeQ[b, 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:26" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#26"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule47_nondegenerate_real : rule47_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule47_nondegenerate.conditions
    rule47_nondegenerate.body rule47_nondegenerate.result rule47_nondegenerate.integrals
    rule47_nondegenerate.substs
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule47_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule47_nondegenerate, Defined, eval, Interp.real, hkn] at h
  have hk : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule47_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkn] at h'
    exact_mod_cast h'
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule47_nondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simp [rule47_nondegenerate, Defined, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one] at h
    tauto
  have hL0 := hD t hF.self_of_nhds
  have hu0 : (env "c" + env "d" * t)⁻¹ ≠ 0 := inv_ne_zero hL0
  have hsub : substAt Interp.real env rule47_nondegenerate.substs "x" "I1" t =
      (env "c" + env "d" * t)⁻¹ := by
    simp [rule47_nondegenerate, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
  have hpos : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t)⁻¹, u ≠ 0 := eventually_ne_nhds hu0
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rule47_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, hD w hw]
    · rw [hsub]
      filter_upwards [hpos] with u hu
      simp [Defined, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hu, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule47_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hd]
    · simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          (Real.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k * ((env "c" + env "d" * t) ^ 2))
          (env "c" + env "d" * t)⁻¹ := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      have h := (hΦ'.comp t (hL.inv hL0)).const_mul (-(env "d")⁻¹)
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule47_nondegenerate.integrals.map (·.1))
            rule47_nondegenerate.substs Φ "x" w) rule47_nondegenerate.result) =
          fun w => -(env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w)⁻¹ := by
        funext w
        simp [rule47_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval Interp.real (Function.update env "x" t) rule47_nondegenerate.body =
          Real.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k := by
        simp [rule47_nondegenerate, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hEF]
      generalize Real.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k = R
      field_simp

theorem rule47_nondegenerate_complex : rule47_nondegenerate.Holds .complex := by
  show AntiderivSubstHolds Interp.complex "x" rule47_nondegenerate.conditions
    rule47_nondegenerate.body rule47_nondegenerate.result rule47_nondegenerate.integrals
    rule47_nondegenerate.substs
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule47_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule47_nondegenerate, Defined, eval, Interp.complex, hkn] at h
  have hk : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule47_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkn] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule47_nondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simp [rule47_nondegenerate, Defined, eval, Interp.complex, hkn, Toolkit.intValue_complex_neg_one] at h
    tauto
  have hL0 := hD t hF.self_of_nhds
  have hu0 : (env "c" + env "d" * t)⁻¹ ≠ 0 := inv_ne_zero hL0
  have hsub : substAt Interp.complex env rule47_nondegenerate.substs "x" "I1" t =
      (env "c" + env "d" * t)⁻¹ := by
    simp [rule47_nondegenerate, substAt, eval, Interp.complex, Toolkit.intValue_complex_neg_one]
  have hpos : ∀ᶠ u : ℂ in 𝓝 (env "c" + env "d" * t)⁻¹, u ≠ 0 := eventually_ne_nhds hu0
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rule47_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, hD w hw]
    · rw [hsub]
      filter_upwards [hpos] with u hu
      simp [Defined, eval, Interp.complex, hkn, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hu, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule47_nondegenerate, Defined, eval, Interp.complex, substEnv, Toolkit.intValue_complex_neg_one, hd]
    · simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          (Complex.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k * ((env "c" + env "d" * t) ^ 2))
          (env "c" + env "d" * t)⁻¹ := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.complex, hkn, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
      have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      have h := (hΦ'.comp t (hL.inv hL0)).const_mul (-(env "d")⁻¹)
      have hfun : (fun w => eval Interp.complex
          (substEnv Interp.complex env (rule47_nondegenerate.integrals.map (·.1))
            rule47_nondegenerate.substs Φ "x" w) rule47_nondegenerate.result) =
          fun w => -(env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w)⁻¹ := by
        funext w
        simp [rule47_nondegenerate, substEnv, substAt, eval, Interp.complex, Toolkit.intValue_complex_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval Interp.complex (Function.update env "x" t) rule47_nondegenerate.body =
          Complex.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k := by
        simp [rule47_nondegenerate, eval, Interp.complex, hkn, Toolkit.intValue_complex_neg_one]
      rw [hEF]
      generalize Complex.sin (env "a" * (env "c" + env "d" * t)⁻¹) ^ k = R
      field_simp

theorem rule48_nondegenerate_real : rule48_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule48_nondegenerate.conditions
    rule48_nondegenerate.body rule48_nondegenerate.result rule48_nondegenerate.integrals
    rule48_nondegenerate.substs
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule48_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule48_nondegenerate, Defined, eval, Interp.real, hkn] at h
  have hk : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule48_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkn] at h'
    exact_mod_cast h'
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule48_nondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simp [rule48_nondegenerate, Defined, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one] at h
    tauto
  have hL0 := hD t hF.self_of_nhds
  have hu0 : (env "c" + env "d" * t)⁻¹ ≠ 0 := inv_ne_zero hL0
  have hsub : substAt Interp.real env rule48_nondegenerate.substs "x" "I1" t =
      (env "c" + env "d" * t)⁻¹ := by
    simp [rule48_nondegenerate, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
  have hpos : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t)⁻¹, u ≠ 0 := eventually_ne_nhds hu0
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule48_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rule48_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, hD w hw]
    · rw [hsub]
      filter_upwards [hpos] with u hu
      simp [Defined, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hu, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule48_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hd]
    · simp only [rule48_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          (Real.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k * ((env "c" + env "d" * t) ^ 2))
          (env "c" + env "d" * t)⁻¹ := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      have h := (hΦ'.comp t (hL.inv hL0)).const_mul (-(env "d")⁻¹)
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule48_nondegenerate.integrals.map (·.1))
            rule48_nondegenerate.substs Φ "x" w) rule48_nondegenerate.result) =
          fun w => -(env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w)⁻¹ := by
        funext w
        simp [rule48_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval Interp.real (Function.update env "x" t) rule48_nondegenerate.body =
          Real.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k := by
        simp [rule48_nondegenerate, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hEF]
      generalize Real.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k = R
      field_simp

theorem rule48_nondegenerate_complex : rule48_nondegenerate.Holds .complex := by
  show AntiderivSubstHolds Interp.complex "x" rule48_nondegenerate.conditions
    rule48_nondegenerate.body rule48_nondegenerate.result rule48_nondegenerate.integrals
    rule48_nondegenerate.substs
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule48_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule48_nondegenerate, Defined, eval, Interp.complex, hkn] at h
  have hk : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule48_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkn] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule48_nondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simp [rule48_nondegenerate, Defined, eval, Interp.complex, hkn, Toolkit.intValue_complex_neg_one] at h
    tauto
  have hL0 := hD t hF.self_of_nhds
  have hu0 : (env "c" + env "d" * t)⁻¹ ≠ 0 := inv_ne_zero hL0
  have hsub : substAt Interp.complex env rule48_nondegenerate.substs "x" "I1" t =
      (env "c" + env "d" * t)⁻¹ := by
    simp [rule48_nondegenerate, substAt, eval, Interp.complex, Toolkit.intValue_complex_neg_one]
  have hpos : ∀ᶠ u : ℂ in 𝓝 (env "c" + env "d" * t)⁻¹, u ≠ 0 := eventually_ne_nhds hu0
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule48_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rule48_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, hD w hw]
    · rw [hsub]
      filter_upwards [hpos] with u hu
      simp [Defined, eval, Interp.complex, hkn, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hu, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule48_nondegenerate, Defined, eval, Interp.complex, substEnv, Toolkit.intValue_complex_neg_one, hd]
    · simp only [rule48_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          (Complex.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k * ((env "c" + env "d" * t) ^ 2))
          (env "c" + env "d" * t)⁻¹ := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.complex, hkn, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
      have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      have h := (hΦ'.comp t (hL.inv hL0)).const_mul (-(env "d")⁻¹)
      have hfun : (fun w => eval Interp.complex
          (substEnv Interp.complex env (rule48_nondegenerate.integrals.map (·.1))
            rule48_nondegenerate.substs Φ "x" w) rule48_nondegenerate.result) =
          fun w => -(env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w)⁻¹ := by
        funext w
        simp [rule48_nondegenerate, substEnv, substAt, eval, Interp.complex, Toolkit.intValue_complex_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval Interp.complex (Function.update env "x" t) rule48_nondegenerate.body =
          Complex.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k := by
        simp [rule48_nondegenerate, eval, Interp.complex, hkn, Toolkit.intValue_complex_neg_one]
      rw [hEF]
      generalize Complex.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k = R
      field_simp

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule32_nondegenerate_real : rule32_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule32_nondegenerate.conditions rule32_nondegenerate.body
    rule32_nondegenerate.result rule32_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule32_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule32_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule32_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule32_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule32_nondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one, Fn.sec]
        at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule32_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hcw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkq, hkk, en1, hm0, hq0, Toolkit.intValue_real_neg_one, Fn.sec, hcw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule32_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule32_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t)) ^ q * ((Real.cos (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, hkk, Fn.sec]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t)) ^ q * ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one, Fn.sec]
    have hfun : (fun w => eval Interp.real (recEnv env (rule32_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule32_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule32_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule32_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sin (env "c" + env "d" * t)) ^ q *
        ((Real.cos (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rule32_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, Fn.sec]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hct, hDt⟩ := hD t hF.self_of_nhds
    have eB : ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.cos (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.cos (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sin (env "c" + env "d" * t)) ^ (q) = QA
    generalize ((Real.cos (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    generalize hE : env "a" + env "b" * Real.cos (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule31_listRule31_real : rule31_listRule31.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule31_listRule31.conditions rule31_listRule31.body
    rule31_listRule31.result rule31_listRule31.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule31_listRule31])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule31_listRule31, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule31_listRule31, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule31_listRule31, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule31_listRule31.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ (m < 0 → env "e" + env "f" * w ≠ 0) ∧
      (q < 0 → Real.cos (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rule31_listRule31, Defined, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, Fn.csc]
        at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule31_listRule31, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkq, hkk, en1, Toolkit.intValue_real_neg_one, Fn.csc, hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule31_listRule31, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule31_listRule31, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t)) ^ q * ((Real.sin (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, hkk, Fn.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t)) ^ q * ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one, Fn.csc]
    have hfun : (fun w => eval Interp.real (recEnv env (rule31_listRule31.integrals.map (·.1)) Φ
        "x" w) rule31_listRule31.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule31_listRule31, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule31_listRule31.body =
        (env "e" + env "f" * t) ^ m * (Real.cos (env "c" + env "d" * t)) ^ q *
        ((Real.sin (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rule31_listRule31, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, Fn.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -⟩ := hD t hF.self_of_nhds
    have eB : ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.sin (env "c" + env "d" * t))⁻¹) := by
      rw [← zpow_add_one₀ (inv_ne_zero hst), sub_add_cancel]
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cos (env "c" + env "d" * t)) ^ (q) = QA
    generalize ((Real.sin (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    generalize hE : env "a" + env "b" * Real.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.9 #26** with `b ≠ 0`, `m > 0` and `n > 0`: `cos / (a + b cos) = 1/b - (a/b) / (a + b cos)`. -/
theorem rubi479r26Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule26_nondegenerate.conditions rule26_nondegenerate.body rule26_nondegenerate.result rule26_nondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule26_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg_n := hc (.gt (.var "n") (.int 0)) (by simp [rule26_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  rcases hk_p : I.toInt? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_p : env "p" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_n
    rw [h_n] at hg_n
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_n
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule26_nondegenerate.body → (env "a" + env "b" * I.cos (env "c" + env "d" * w)) ≠ 0 := by
    intro w h
    simp [rule26_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at h
    tauto
  have hD' : ∀ w, Defined I (Function.update env "x" w) rule26_nondegenerate.body →
      Defined I (Function.update env "x" w) rule26_nondegenerate.body := fun _ h => h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rule26_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
    · filter_upwards [hF] with w hw
      have hA := hD w hw
      have hw' := hw
      simp [rule26_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw'
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, hA]
      exact ⟨hw'.1.1, fun h => absurd h (by omega)⟩
  · exact Eventually.of_forall fun w => by
      simp [rule26_nondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, hb0]
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ l * I.cos (env "c" + env "d" * t) ^ (j - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ l * I.cos (env "c" + env "d" * t) ^ (j - 1) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule26_nondegenerate.body = (env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) ^ l * I.cos (env "c" + env "d" * t) ^ j * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rule26_nondegenerate, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (recEnv env (rule26_nondegenerate.integrals.map (·.1)) Φ "x" w) rule26_nondegenerate.result) =
        fun w => 1 * (env "b")⁻¹ * Φ "I1" w + -1 * env "a" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule26_nondegenerate, eval, recEnv, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hS : I.cos (env "c" + env "d" * t) ^ j = I.cos (env "c" + env "d" * t) ^ (j - 1) * I.cos (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hS]
    have hAA : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ ht
    have hbb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.cos (env "c" + env "d" * t) ^ (j - 1) = R
    generalize I.sin (env "c" + env "d" * t) ^ l = Q
    generalize (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = bi at hbb ⊢
    linear_combination (-((P * Q * R) * bi)) * hAA + ((P * Q * R) * I.cos (env "c" + env "d" * t) * Ai) * hbb

theorem rule26_nondegenerate_real : rule26_nondegenerate.Holds .real :=
  rubi479r26Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule26_nondegenerate_complex : rule26_nondegenerate.Holds .complex :=
  rubi479r26Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule26_listRule26_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26_listRule26.conditions rule26_listRule26.body
        rule26_listRule26.result rule26_listRule26.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule26_listRule26, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := I.sin (c + d * x)) (e := (k3 : 𝕜)) (r := I.sin (c + d * x) ^ k3) k3
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp3 := L.int_pow (v := I.cos (c + d * x)) (e := (k2 : 𝕜)) (r := I.cos (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hz1 : I.cos (c + d * x) ^ (k2 - 1) = I.cos (c + d * x) ^ k2 * (I.cos (c + d * x))⁻¹ :=
      zpow_shift (n := k2) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := I.cos (c + d * x)) (e := (k2 : 𝕜) + -1 * 1) (r := I.cos
      (c + d * x) ^ k2 * (I.cos (c + d * x))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp4.1⟩, ⟨⟨hp1.1, hp2.1⟩, hp4.1⟩, H8⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize X1 ^ k3 = X4 at *
  generalize X2 ^ k2 = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule26_listRule26_fractional_real : rule26_listRule26.HoldsF .real :=
    rule26_listRule26_linear Laws.real

theorem rule26_listRule26_fractional_complex : rule26_listRule26.HoldsF .complex :=
    rule26_listRule26_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology
open OSR.IntegrationNum1.Helpers (migrated)
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

/-- integration.rubi_4_7_9_r28 with non-degeneracy conditions (numerically checked) -/
def rule28_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r28_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 10613
  description := "RUBI 4.7.9 #28"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:28" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#28"

theorem rule28_nondegenerate_real : rule28_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
    rule28_nondegenerate.result rule28_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule28_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hqne : q ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rule28_nondegenerate])
    simp [Cond.Holds, Defined, eval, (intValue?_eq _ _).1 hkq, hz] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rule28_nondegenerate])
    simp [Cond.Holds, Defined, eval, (intValue?_eq _ _).1 hkk, hz] at h
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have hka : k < 1 → k < 0 := by omega
  have hkb : k + -1 < 0 → k < 0 := by omega
  have hkc : k + 1 < 0 → k < 0 := by omega
  have hkd : k ≤ 0 → k < 0 := by omega
  have hke : k < -1 → k < 0 := by omega
  have hqa : q < 1 → q < 0 := by omega
  have hqb : q + -1 < 0 → q < 0 := by omega
  have hqc : q + 1 < 0 → q < 0 := by omega
  have hqd : q ≤ 0 → q < 0 := by omega
  have hqe : q < -1 → q < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule28_nondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧ (q < 0 → Real.sin (env "c" + env "d" * w) ≠ 0) ∧
      (k < 0 → Real.cot (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, ep1, en1, Toolkit.intValue_real_neg_one, hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule28_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t)) ^ (q - 1) *
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, ep1, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t)) ^ (q - 1) *
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, ep1, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule28_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule28_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule28_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule28_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sin (env "c" + env "d" * t)) ^ q *
        (Real.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rule28_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -, hqt, hkt⟩ := hD t hF.self_of_nhds
    have eA : (Real.sin (env "c" + env "d" * t)) ^ (q) =
        (Real.sin (env "c" + env "d" * t)) ^ (q - 1) * (Real.sin (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of (Real.sin (env "c" + env "d" * t)) (q - 1) 1
        (by by_cases h : q < 0; exacts [Or.inl (hqt h), Or.inr (by omega)])
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    have eB : (Real.cot (env "c" + env "d" * t)) ^ (k) =
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) * (Real.cot (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of (Real.cot (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sin (env "c" + env "d" * t)) ^ (q - 1) = QA
    generalize (Real.cot (env "c" + env "d" * t)) ^ (k - 1) = QB
    simp only [Real.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Real.cos (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule28_nondegenerate_complex : rule28_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
    rule28_nondegenerate.result rule28_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule28_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk] at h
  have hqne : q ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rule28_nondegenerate])
    simp [Cond.Holds, Defined, eval, (intValue?_eq _ _).1 hkq, hz] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rule28_nondegenerate])
    simp [Cond.Holds, Defined, eval, (intValue?_eq _ _).1 hkk, hz] at h
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have hka : k < 1 → k < 0 := by omega
  have hkb : k + -1 < 0 → k < 0 := by omega
  have hkc : k + 1 < 0 → k < 0 := by omega
  have hkd : k ≤ 0 → k < 0 := by omega
  have hke : k < -1 → k < 0 := by omega
  have hqa : q < 1 → q < 0 := by omega
  have hqb : q + -1 < 0 → q < 0 := by omega
  have hqc : q + 1 < 0 → q < 0 := by omega
  have hqd : q ≤ 0 → q < 0 := by omega
  have hqe : q < -1 → q < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule28_nondegenerate.body →
      Complex.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.cos (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧ (q < 0 → Complex.sin (env "c" + env "d" * w) ≠ 0) ∧
      (k < 0 → Complex.cot (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rule28_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.complex, hkm, ep1, en1, Toolkit.intValue_complex_neg_one, hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule28_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sin (env "c" + env "d" * t)) ^ (q - 1) *
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, ep1, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sin (env "c" + env "d" * t)) ^ (q - 1) *
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, ep1, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule28_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule28_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule28_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval Interp.complex (Function.update env "x" t) rule28_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sin (env "c" + env "d" * t)) ^ q *
        (Complex.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rule28_nondegenerate, eval, Interp.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -, hqt, hkt⟩ := hD t hF.self_of_nhds
    have eA : (Complex.sin (env "c" + env "d" * t)) ^ (q) =
        (Complex.sin (env "c" + env "d" * t)) ^ (q - 1) * (Complex.sin (env "c" + env "d" * t)) :=
        by
      have := Toolkit.zpow_add_natCast_of (Complex.sin (env "c" + env "d" * t)) (q - 1) 1
        (by by_cases h : q < 0; exacts [Or.inl (hqt h), Or.inr (by omega)])
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    have eB : (Complex.cot (env "c" + env "d" * t)) ^ (k) =
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) * (Complex.cot (env "c" + env "d" * t)) :=
        by
      have := Toolkit.zpow_add_natCast_of (Complex.cot (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sin (env "c" + env "d" * t)) ^ (q - 1) = QA
    generalize (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) = QB
    simp only [Complex.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Complex.cos (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

/-- integration.rubi_4_7_9_r29 with non-degeneracy conditions (numerically checked) -/
def rule29_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r29_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 10614
  description := "RUBI 4.7.9 #29"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:29" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#29"

theorem rule29_nondegenerate_real : rule29_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule29_nondegenerate.conditions rule29_nondegenerate.body
    rule29_nondegenerate.result rule29_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule29_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rule29_nondegenerate])
    simp [Cond.Holds, Defined, eval, (intValue?_eq _ _).1 hkk, hz] at h
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have hka : k < 1 → k < 0 := by omega
  have hkb : k + -1 < 0 → k < 0 := by omega
  have hkc : k + 1 < 0 → k < 0 := by omega
  have hkd : k ≤ 0 → k < 0 := by omega
  have hke : k < -1 → k < 0 := by omega
  have hqc : q + 1 < 0 → q < 0 := by omega
  have hqe : q < -1 → q < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule29_nondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧ (q < 0 → Real.cos (env "c" + env "d" * w) ≠ 0) ∧
      (k < 0 → Real.cot (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rule29_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule29_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkq, hkk, en1, ep1', Toolkit.intValue_real_neg_one,
          hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule29_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule29_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t)) ^ q * (Real.cot (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t)) ^ (q + 1) *
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, ep1', Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule29_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule29_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule29_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule29_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cos (env "c" + env "d" * t)) ^ q *
        (Real.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rule29_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -, hqt, hkt⟩ := hD t hF.self_of_nhds
    have eA : (Real.cos (env "c" + env "d" * t)) ^ (q + 1) =
        (Real.cos (env "c" + env "d" * t)) ^ (q) * (Real.cos (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of (Real.cos (env "c" + env "d" * t)) (q) 1
        (by by_cases h : q < 0; exacts [Or.inl (hqt h), Or.inr (by omega)])
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : (Real.cot (env "c" + env "d" * t)) ^ (k) =
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) * (Real.cot (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of (Real.cot (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cos (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Real.cot (env "c" + env "d" * t)) ^ (k - 1) = QB
    simp only [Real.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Real.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule29_nondegenerate_complex : rule29_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule29_nondegenerate.conditions rule29_nondegenerate.body
    rule29_nondegenerate.result rule29_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule29_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, Interp.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rule29_nondegenerate])
    simp [Cond.Holds, Defined, eval, (intValue?_eq _ _).1 hkk, hz] at h
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have hka : k < 1 → k < 0 := by omega
  have hkb : k + -1 < 0 → k < 0 := by omega
  have hkc : k + 1 < 0 → k < 0 := by omega
  have hkd : k ≤ 0 → k < 0 := by omega
  have hke : k < -1 → k < 0 := by omega
  have hqc : q + 1 < 0 → q < 0 := by omega
  have hqe : q < -1 → q < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule29_nondegenerate.body →
      Complex.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.sin (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧ (q < 0 → Complex.cos (env "c" + env "d" * w) ≠ 0) ∧
      (k < 0 → Complex.cot (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rule29_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule29_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.complex, hkm, hkq, hkk, en1, ep1',
          Toolkit.intValue_complex_neg_one, hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule29_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rule29_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.cos (env "c" + env "d" * t)) ^ q * (Complex.cot (env "c" + env "d" * t)) ^ k) t :=
        by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, hkq, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.cos (env "c" + env "d" * t)) ^ (q + 1) *
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, en1, ep1', Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule29_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule29_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule29_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval Interp.complex (Function.update env "x" t) rule29_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.cos (env "c" + env "d" * t)) ^ q *
        (Complex.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rule29_nondegenerate, eval, Interp.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -, hqt, hkt⟩ := hD t hF.self_of_nhds
    have eA : (Complex.cos (env "c" + env "d" * t)) ^ (q + 1) =
        (Complex.cos (env "c" + env "d" * t)) ^ (q) * (Complex.cos (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of (Complex.cos (env "c" + env "d" * t)) (q) 1
        (by by_cases h : q < 0; exacts [Or.inl (hqt h), Or.inr (by omega)])
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : (Complex.cot (env "c" + env "d" * t)) ^ (k) =
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) * (Complex.cot (env "c" + env "d" * t)) :=
        by
      have := Toolkit.zpow_add_natCast_of (Complex.cot (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.cos (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) = QB
    simp only [Complex.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Complex.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

/-- rubi_4_7_9_r27 with NeQ[b, 0] (numerically checked) -/
def rule27_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r27_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9120
  description := "rubi_4_7_9_r27 with NeQ[b, 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:27" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#27"

/-- **4.7.9 #27** with `b ≠ 0`, `n ≠ 0`, `p ≠ 0`: `cos tan = sin` splits `cos tan / (a + b sin)`.** -/
theorem rubi479r27Nondeg_holds (I : Interp 𝕜)
    (htan : ∀ u : 𝕜, I.tanDefined u → I.tan u * I.cos u = I.sin u) :
    AntiderivRecHolds I "x" rule27_nondegenerate.conditions rule27_nondegenerate.body rule27_nondegenerate.result rule27_nondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule27_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hp_n : j ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rule27_nondegenerate])
    simp [Cond.Holds, Defined, eval, h_n, hz] at h
  have hj1 : j + -1 < 0 → j < 0 := by omega
  have hj2 : j < 1 → j < 0 := by omega
  have hj3 : j ≤ 0 → j < 0 := by omega
  have hj4 : j + 1 < 0 → j < 0 := by omega
  rcases hk_p : I.toInt? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_p : env "p" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hp_p : l ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rule27_nondegenerate])
    simp [Cond.Holds, Defined, eval, h_p, hz] at h
  have hl1 : l + -1 < 0 → l < 0 := by omega
  have hl2 : l < 1 → l < 0 := by omega
  have hl3 : l ≤ 0 → l < 0 := by omega
  have hl4 : l + 1 < 0 → l < 0 := by omega
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "p" + -1 * 1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : I.toInt? (env "p" + -1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rule27_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at h0
  have htd : I.tanDefined (env "c" + env "d" * t) := by tauto
  have hA0 : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ≠ 0 := by tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rule27_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', e2, e2', Toolkit.toInt_neg_one]
      first | done | tauto
  · exact Eventually.of_forall fun w => by simp [rule27_nondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, hb0]
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((((env "e" + (env "f" * t)) ^ k * I.cos (env "c" + (env "d" * t)) ^ (l + ((-1) * 1))) * I.tan (env "c" + (env "d" * t)) ^ (j + ((-1) * 1)))) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', e2, e2', Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((((env "e" + (env "f" * t)) ^ k * I.cos (env "c" + (env "d" * t)) ^ (l + ((-1) * 1))) * I.tan (env "c" + (env "d" * t)) ^ (j + ((-1) * 1))) * (env "a" + (env "b" * I.sin (env "c" + (env "d" * t))))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', e2, e2', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule27_nondegenerate.body = ((((env "e" + (env "f" * t)) ^ k * I.cos (env "c" + (env "d" * t)) ^ l) * I.tan (env "c" + (env "d" * t)) ^ j) * (env "a" + (env "b" * I.sin (env "c" + (env "d" * t))))⁻¹) := by
      simp [rule27_nondegenerate, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (recEnv env (rule27_nondegenerate.integrals.map (·.1)) Φ "x" w) rule27_nondegenerate.result) =
        fun w => (((1 * (env "b")⁻¹) * Φ "I1" w) + ((((-1) * env "a") * (env "b")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule27_nondegenerate, eval, recEnv, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hs_j : I.tan (env "c" + env "d" * t) ^ j = I.tan (env "c" + env "d" * t) ^ (j - 1) * I.tan (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (by by_cases h : j < 0; exacts [Or.inl (by tauto), Or.inr (by omega)]), sub_add_cancel]
    have hs_l : I.cos (env "c" + env "d" * t) ^ l = I.cos (env "c" + env "d" * t) ^ (l - 1) * I.cos (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (by by_cases h : l < 0; exacts [Or.inl (by tauto), Or.inr (by omega)]), sub_add_cancel]
    rw [hs_j, hs_l, show j + -1 * 1 = j - 1 by ring, show l + -1 * 1 = l - 1 by ring]

    have hts := htan _ htd
    have hAA : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) * (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ hA0
    have haa : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.tan (env "c" + env "d" * t) ^ (j - 1) = Tn1
    generalize I.cos (env "c" + env "d" * t) ^ (l - 1) = Cp1
    generalize (env "a" + env "b" * I.sin (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "b")⁻¹ = ai at haa ⊢
    linear_combination (P * Tn1 * Cp1) * ((-ai) * hAA + (I.sin (env "c" + env "d" * t) * Ai) * haa - Ai * hts)

theorem rule27_nondegenerate_real : rule27_nondegenerate.Holds .real :=
  rubi479r27Nondeg_holds Interp.real (fun u hu => by
    show Real.tan u * Real.cos u = Real.sin u
    rw [Real.tan_eq_sin_div_cos]; exact div_mul_cancel₀ _ hu)

theorem rule27_nondegenerate_complex : rule27_nondegenerate.Holds .complex :=
  rubi479r27Nondeg_holds Interp.complex (fun u hu => by
    show Complex.tan u * Complex.cos u = Complex.sin u
    rw [Complex.tan]; exact div_mul_cancel₀ _ hu)

/-- rubi_4_7_9_r30 with NeQ[a, 0] (numerically checked) -/
def rule30_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r30_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9087
  description := "rubi_4_7_9_r30 with NeQ[a, 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:30" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#30"

/-- **4.7.9 #30** with `a ≠ 0`, `n ≠ 0`: with `sin = tan cos`, `tan / (a + b cos) = tan/a - (b/a) sin / (a + b cos)`.** -/
theorem rubi479r30Nondeg_holds (I : Interp 𝕜)
    (htan : ∀ u : 𝕜, I.tanDefined u → I.tan u * I.cos u = I.sin u) :
    AntiderivRecHolds I "x" rule30_nondegenerate.conditions rule30_nondegenerate.body rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  intro env hc t hF
  have ha0 : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule30_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hp_n : j ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rule30_nondegenerate])
    simp [Cond.Holds, Defined, eval, h_n, hz] at h
  have hj1 : j + -1 < 0 → j < 0 := by omega
  have hj2 : j < 1 → j < 0 := by omega
  have hj3 : j ≤ 0 → j < 0 := by omega
  have hj4 : j + 1 < 0 → j < 0 := by omega
  rcases hk_p : I.toInt? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_p : env "p" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hl4 : l + 1 < 0 → l < 0 := by omega
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "p" + 1) = some (l + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rule30_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at h0
  have htd : I.tanDefined (env "c" + env "d" * t) := by tauto
  have hA0 : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ≠ 0 := by tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rule30_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_m, hk_n, hk_p, e1, e1', e2, Toolkit.toInt_neg_one]
      first | done | tauto
  · exact Eventually.of_forall fun w => by simp [rule30_nondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, ha0]
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((((env "e" + (env "f" * t)) ^ k * I.sin (env "c" + (env "d" * t)) ^ l) * I.tan (env "c" + (env "d" * t)) ^ j)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', e2, Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((((env "e" + (env "f" * t)) ^ k * I.sin (env "c" + (env "d" * t)) ^ (l + 1)) * I.tan (env "c" + (env "d" * t)) ^ (j + ((-1) * 1))) * (env "a" + (env "b" * I.cos (env "c" + (env "d" * t))))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, e1, e1', e2, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule30_nondegenerate.body = ((((env "e" + (env "f" * t)) ^ k * I.sin (env "c" + (env "d" * t)) ^ l) * I.tan (env "c" + (env "d" * t)) ^ j) * (env "a" + (env "b" * I.cos (env "c" + (env "d" * t))))⁻¹) := by
      simp [rule30_nondegenerate, eval, hk_m, hk_n, hk_p, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (recEnv env (rule30_nondegenerate.integrals.map (·.1)) Φ "x" w) rule30_nondegenerate.result) =
        fun w => (((1 * (env "a")⁻¹) * Φ "I1" w) + ((((-1) * env "b") * (env "a")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule30_nondegenerate, eval, recEnv, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hs_j : I.tan (env "c" + env "d" * t) ^ j = I.tan (env "c" + env "d" * t) ^ (j - 1) * I.tan (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (by by_cases h : j < 0; exacts [Or.inl (by tauto), Or.inr (by omega)]), sub_add_cancel]
    have hs_l : I.sin (env "c" + env "d" * t) ^ (l + 1) = I.sin (env "c" + env "d" * t) ^ l * I.sin (env "c" + env "d" * t) := Toolkit.zpow_add_one_of _ _ (by by_cases h : l < 0; exacts [Or.inl (by tauto), Or.inr (by omega)])
    rw [hs_j, hs_l, show j + -1 * 1 = j - 1 by ring]

    have hts := htan _ htd
    have hAA : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ hA0
    have haa : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.tan (env "c" + env "d" * t) ^ (j - 1) = Tn1
    generalize I.sin (env "c" + env "d" * t) ^ l = Sp
    generalize (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "a")⁻¹ = ai at haa ⊢
    linear_combination (P * Tn1 * Sp) * ((I.tan (env "c" + env "d" * t) * Ai) * haa - (I.tan (env "c" + env "d" * t) * ai) * hAA + (env "b" * ai * Ai) * hts)

theorem rule30_nondegenerate_real : rule30_nondegenerate.Holds .real :=
  rubi479r30Nondeg_holds Interp.real (fun u hu => by
    show Real.tan u * Real.cos u = Real.sin u
    rw [Real.tan_eq_sin_div_cos]; exact div_mul_cancel₀ _ hu)

theorem rule30_nondegenerate_complex : rule30_nondegenerate.Holds .complex :=
  rubi479r30Nondeg_holds Interp.complex (fun u hu => by
    show Complex.tan u * Complex.cos u = Complex.sin u
    rw [Complex.tan]; exact div_mul_cancel₀ _ hu)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_listRule27_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27_listRule27.conditions rule27_listRule27.body rule27_listRule27.result rule27_listRule27.integrals := by
  refine L.reduction (derivative% rule27_listRule27) rfl (by decide) fun env hc x hF => ?_
  simp only [rule27_listRule27, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7, H8⟩, H9⟩ := hF
  have hp4 := L.shift (v := I.cos (c + d * x)) (e := p + -1 * 1) (r := P.pow (I.cos (c + d * x)) p * (I.cos (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat])
  have hp5 := L.shift (v := I.tan (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.tan (c + d * x)) n * (I.tan (c + d * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, ⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, H9⟩, ⟨H4, H4⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (I.cos (c + d * x)) p * P.pow (e + f * x) m * P.pow (I.tan (c + d * x)) n)) / (I.tan (c + d * x) * (a + b * I.sin (c + d * x)))) (L.fn.tan_eq (c + d * x)) ?_
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx2 : I.tan (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.tan (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize I.sin (c + d * x) = X6 at *
  generalize eD1 : a + b * X6 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule27_listRule27_fractional_real : rule27_listRule27.HoldsF .real := rule27_listRule27_reduction Laws.real

theorem rule27_listRule27_fractional_complex : rule27_listRule27.HoldsF .complex := rule27_listRule27_reduction Laws.complex

theorem rule28_listRule28_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule28_listRule28.conditions rule28_listRule28.body rule28_listRule28.result rule28_listRule28.integrals := by
  refine L.reduction (derivative% rule28_listRule28) rfl (by decide) fun env hc x hF => ?_
  simp only [rule28_listRule28, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7, H8⟩, H9⟩ := hF
  have hp4 := L.shift (v := I.sin (c + d * x)) (e := p + -1 * 1) (r := P.pow (I.sin (c + d * x)) p * (I.sin (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat])
  have hp5 := L.shift (v := I.fn .cot (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.fn .cot (c + d * x)) n * (I.fn .cot (c + d * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, ⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, H9⟩, ⟨H4, H4⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (I.fn .cot (c + d * x)) n * P.pow (e + f * x) m * P.pow (I.sin (c + d * x)) p)) / (I.fn .cot (c + d * x) * (a + b * I.cos (c + d * x)))) (L.fn.cot_eq (c + d * x)) ?_
  have hx1 : I.fn .cot (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.fn .cot (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize I.cos (c + d * x) = X6 at *
  generalize eD1 : a + b * X6 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule28_listRule28_fractional_real : rule28_listRule28.HoldsF .real := rule28_listRule28_reduction Laws.real

theorem rule28_listRule28_fractional_complex : rule28_listRule28.HoldsF .complex := rule28_listRule28_reduction Laws.complex

theorem rule29_listRule29_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29_listRule29.conditions rule29_listRule29.body rule29_listRule29.result rule29_listRule29.integrals := by
  refine L.reduction (derivative% rule29_listRule29) rfl (by decide) fun env hc x hF => ?_
  simp only [rule29_listRule29, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  have H3 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7, H8⟩, H9⟩ := hF
  have hp4 := L.shift (v := I.cos (c + d * x)) (e := p + 1) (r := P.pow (I.cos (c + d * x)) p * I.cos (c + d * x)) 1 (1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat])
  have hp5 := L.shift (v := I.fn .cot (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.fn .cot (c + d * x)) n * (I.fn .cot (c + d * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H5, H6⟩, H7, H8⟩, ⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, H9⟩, ⟨H3, H3⟩, ?_⟩
  refine eq_of_relation ((P.pow (I.cos (c + d * x)) p * P.pow (I.fn .cot (c + d * x)) n * P.pow (e + f * x) m * b * I.sin (c + d * x)) / (a * I.fn .cot (c + d * x) * (a + b * I.sin (c + d * x)))) (L.fn.cot_eq (c + d * x)) ?_
  have hx1 : I.fn .cot (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : I.sin (c + d * x) ≠ 0 := (L.fn.cot_ne _ H7)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.fn .cot (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize I.sin (c + d * x) = X6 at *
  generalize eD1 : a + b * X6 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule29_listRule29_fractional_real : rule29_listRule29.HoldsF .real := rule29_listRule29_reduction Laws.real

theorem rule29_listRule29_fractional_complex : rule29_listRule29.HoldsF .complex := rule29_listRule29_reduction Laws.complex

theorem rule30_listRule30_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule30_listRule30.conditions rule30_listRule30.body rule30_listRule30.result rule30_listRule30.integrals := by
  refine L.reduction (derivative% rule30_listRule30) rfl (by decide) fun env hc x hF => ?_
  simp only [rule30_listRule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  have H3 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7, H8⟩, H9⟩ := hF
  have hp4 := L.shift (v := I.sin (c + d * x)) (e := p + 1) (r := P.pow (I.sin (c + d * x)) p * I.sin (c + d * x)) 1 (1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat])
  have hp5 := L.shift (v := I.tan (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.tan (c + d * x)) n * (I.tan (c + d * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H5, H6⟩, H7, H8⟩, ⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, H9⟩, ⟨H3, H3⟩, ?_⟩
  refine eq_of_relation ((P.pow (e + f * x) m * P.pow (I.sin (c + d * x)) p * P.pow (I.tan (c + d * x)) n * b * I.cos (c + d * x)) / (a * I.tan (c + d * x) * (a + b * I.cos (c + d * x)))) (L.fn.tan_eq (c + d * x)) ?_
  have hx1 : I.cos (c + d * x) ≠ 0 := (L.fn.tan_ne _ H7)
  have hx2 : I.tan (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.tan (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize I.cos (c + d * x) = X6 at *
  generalize eD1 : a + b * X6 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule30_listRule30_fractional_real : rule30_listRule30.HoldsF .real := rule30_listRule30_reduction Laws.real

theorem rule30_listRule30_fractional_complex : rule30_listRule30.HoldsF .complex := rule30_listRule30_reduction Laws.complex

theorem rule31_listRule31_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31_listRule31.conditions rule31_listRule31.body rule31_listRule31.result rule31_listRule31.integrals := by
  refine L.reduction (derivative% rule31_listRule31) rfl (by decide) fun env hc x hF => ?_
  simp only [rule31_listRule31, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  have H3 := hc
  obtain ⟨⟨⟨H5, H6⟩, H7, H8⟩, H9⟩ := hF
  have hp4 := L.shift (v := I.fn .csc (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.fn .csc (c + d * x)) n * (I.fn .csc (c + d * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat])
  simp only [hp4.2, and_true]
  refine ⟨⟨⟨⟨H5, H6⟩, H7, H8⟩, ⟨⟨H5, H6⟩, H7, hp4.1⟩, H9⟩, ⟨H3, H3⟩, ?_⟩
  refine eq_of_relation ((P.pow (I.cos (c + d * x)) p * P.pow (I.fn .csc (c + d * x)) n * P.pow (e + f * x) m * b) / (a * (a + b * I.sin (c + d * x)))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.fn .csc (c + d * x) = X2 at *
  generalize P.pow (e + f * x) m = X3 at *
  generalize P.pow X1 p = X4 at *
  generalize P.pow X2 n = X5 at *
  generalize I.sin (c + d * x) = X6 at *
  generalize eD1 : a + b * X6 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule31_listRule31_fractional_real : rule31_listRule31.HoldsF .real := rule31_listRule31_reduction Laws.real

theorem rule31_listRule31_fractional_complex : rule31_listRule31.HoldsF .complex := rule31_listRule31_reduction Laws.complex

end

end OSR.Rubi.S4_7_9

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_7_9.rule26_listRule26_complex : OSR.Rubi.S4_7_9.rule26_listRule26.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_9.rule26_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_9.rule26_listRule26, OSR.Rubi.S4_7_9.rule26_nondegenerate]) (by simp)
    OSR.Rubi.S4_7_9.rule26_nondegenerate_complex

theorem OSR.Rubi.S4_7_9.rule26_listRule26_real : OSR.Rubi.S4_7_9.rule26_listRule26.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_9.rule26_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_9.rule26_listRule26, OSR.Rubi.S4_7_9.rule26_nondegenerate]) (by simp)
    OSR.Rubi.S4_7_9.rule26_nondegenerate_real

theorem OSR.Rubi.S4_7_9.rule32_real : OSR.Rubi.S4_7_9.rule32.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_9.rule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_9.rule32, OSR.Rubi.S4_7_9.rule32_nondegenerate]) (by simp)
    OSR.Rubi.S4_7_9.rule32_nondegenerate_real

theorem OSR.Rubi.S4_7_9.rule47_complex : OSR.Rubi.S4_7_9.rule47.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_9.rule47_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_9.rule47, OSR.Rubi.S4_7_9.rule47_nondegenerate]) (by simp)
    OSR.Rubi.S4_7_9.rule47_nondegenerate_complex

theorem OSR.Rubi.S4_7_9.rule47_real : OSR.Rubi.S4_7_9.rule47.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_9.rule47_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_9.rule47, OSR.Rubi.S4_7_9.rule47_nondegenerate]) (by simp)
    OSR.Rubi.S4_7_9.rule47_nondegenerate_real

theorem OSR.Rubi.S4_7_9.rule48_complex : OSR.Rubi.S4_7_9.rule48.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_9.rule48_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_9.rule48, OSR.Rubi.S4_7_9.rule48_nondegenerate]) (by simp)
    OSR.Rubi.S4_7_9.rule48_nondegenerate_complex

theorem OSR.Rubi.S4_7_9.rule48_real : OSR.Rubi.S4_7_9.rule48.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_9.rule48_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_9.rule48, OSR.Rubi.S4_7_9.rule48_nondegenerate]) (by simp)
    OSR.Rubi.S4_7_9.rule48_nondegenerate_real

theorem OSR.Rubi.S4_7_9.rule49_real : OSR.Rubi.S4_7_9.rule49.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_9.rule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_9.rule49, OSR.Rubi.S4_7_9.rule49_nondegenerate]) (by simp)
    OSR.Rubi.S4_7_9.rule49_nondegenerate_real

theorem OSR.Rubi.S4_7_9.rule50_real : OSR.Rubi.S4_7_9.rule50.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_9.rule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_9.rule50, OSR.Rubi.S4_7_9.rule50_nondegenerate]) (by simp)
    OSR.Rubi.S4_7_9.rule50_nondegenerate_real
