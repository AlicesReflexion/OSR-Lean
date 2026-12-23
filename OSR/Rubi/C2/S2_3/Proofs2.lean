module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Lemmas
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Exponential
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open Lean.Parser.Tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {K : Type} [RCLike K]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_2_3_r37 with non-degeneracy conditions (numerically checked) -/
def rule41_nondegenerate : CRule where
  id := "integration.rubi_2_3_r37_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:37"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.pow (.var "F") (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))]
  independent := ["F", "a", "b", "c"]
  conditions := [.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 5500
  description := "RUBI 2.3 #37"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:37" "2 Exponentials/2.3 Miscellaneous exponentials.m#37"

end

section
open Lean.Parser.Tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {K : Type} [RCLike K]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_2_3_r32 with NeQ[d, 0] (numerically checked) -/
def rule36_nondegenerate : CRule where
  id := "integration.rubi_2_3_r32_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.var "b")) (.pow (.var "d") (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9074
  description := "rubi_2_3_r32 with NeQ[d, 0] (numerically checked)"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:32" "2 Exponentials/2.3 Miscellaneous exponentials.m#32"

/-- rubi_2_3_r33 with NeQ[d, 0] (numerically checked) -/
def rule37_nondegenerate : CRule where
  id := "integration.rubi_2_3_r33_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "b") (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9088
  description := "rubi_2_3_r33 with NeQ[d, 0] (numerically checked)"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:33" "2 Exponentials/2.3 Miscellaneous exponentials.m#33"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi_2_3_r23 with NeQ[Multiply[Add[m, 1], Power[f, 2]], 0]; NeQ[Multiply[Power[f, 2], Add[m, 1]], 0]; GtQ[F, 0] -/
def rule27_nondegenerate : CRule where
  id := "integration.rubi_2_3_r23_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "f") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.var "d") (.int 2))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "f") (.int 2))) (.int 0),
    .ne (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9352
  description := "rubi_2_3_r23 with NeQ[Multiply[Add[m, 1], Power[f, 2]], 0]; NeQ[Multiply[Power[f, 2], Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Helpers.migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:23" "2 Exponentials/2.3 Miscellaneous exponentials.m#23"

/-- rubi_2_3_r24 with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0] -/
def rule28_nondegenerate : CRule where
  id := "integration.rubi_2_3_r24_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 2),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9353
  description := "rubi_2_3_r24 with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Helpers.migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:24" "2 Exponentials/2.3 Miscellaneous exponentials.m#24"

/-- rubi_2_3_r26 with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0] -/
def rule30_nondegenerate : CRule where
  id := "integration.rubi_2_3_r26_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9354
  description := "rubi_2_3_r26 with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Helpers.migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:26" "2 Exponentials/2.3 Miscellaneous exponentials.m#26"

/-- rubi_2_3_r35 with NeQ[Multiply[h, Add[m, 1]], 0]; GtQ[F, 0] -/
def rule39_nondegenerate : CRule where
  id := "integration.rubi_2_3_r35_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9355
  description := "rubi_2_3_r35 with NeQ[Multiply[h, Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Helpers.migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:35" "2 Exponentials/2.3 Miscellaneous exponentials.m#35"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi23r23Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    AntiderivRecHolds I "x" rule27_nondegenerate.conditions rule27_nondegenerate.body rule27_nondegenerate.result rule27_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rule27_nondegenerate])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rule27_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule27_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "f") (.int 2))) (.int 0)) (by simp [rule27_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "f" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule27_nondegenerate.body →
      (env "e" + env "f" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "a" + env "b" * (env "c" + env "d" * w) ^ 2) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rule27_nondegenerate, Defined, eval, hk_m, hk0, Toolkit.toInt_two] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨hu0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  rcases eq_or_ne (env "d") 0 with hd | hd0
  · have hNa : I.toInt? (env "a" + env "b" * env "c" ^ 2) = some N0 := by simpa [hd] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      · obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
        simp [Defined, eval, hk_m, em1, em2, Toolkit.toInt_two, h1, hN, hNF', hk1]
        first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rule27_nondegenerate, Defined, eval, recEnv, hk_m, em1, ek1, Toolkit.toInt_two, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
      obtain ⟨hΦ1, hΦ2⟩ := hΦ
      have hfun : (fun w => eval I (recEnv env (rule27_nondegenerate.integrals.map (·.1)) Φ "x" w) rule27_nondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w + 0 * Φ "I2" w := by
        funext w
        simp [rule27_nondegenerate, eval, recEnv, hk_m, em1, em2, Toolkit.toInt_two, ek1, ek2, hd, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rule27_nondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rule27_nondegenerate, eval, hk_m, em1, em2, Toolkit.toInt_two, hd, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine ((((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).add (hΦ2.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring
  · have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b" * (env "c" + env "d" * w) ^ 2 = n := by
      filter_upwards [hF] with w hw
      obtain ⟨-, N, hN, -⟩ := hBody w hw
      exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
    have hdz := Toolkit.eventually_deriv_zero hint (g := fun w => env "a" + env "b" * (env "c" + env "d" * w) ^ 2)
      (g' := fun w => env "b" * ((2 : ℕ) * (env "c" + env "d" * w) ^ (2 - 1) * env "d"))
      (Eventually.of_forall fun w => by
        have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") w := by
          simpa using ((hasDerivAt_id w).const_mul (env "d")).const_add (env "c")
        exact (hl.pow 2).const_mul _ |>.const_add _) hev
    have hb0 : env "b" = 0 := by
      obtain ⟨w, hwt, hw⟩ := Toolkit.exists_ne_of_eventually hdz
      have ht := hdz.self_of_nhds
      by_contra hb
      have key : ∀ z, env "c" + env "d" * z = 0 → env "c" + env "d" * z = 0 := by
        intro z hz
        exact hz
      have e1 := key t (by simpa [hb, hd0, h2] using ht)
      have e2 := key w (by simpa [hb, hd0, h2] using hw)
      apply hwt
      have : env "d" * (w - t) = 0 := by linear_combination e2 - e1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hd0
      · exact sub_eq_zero.1 h
    have hNa : I.toInt? (env "a") = some N0 := by simpa [hb0] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      · obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
        simp [Defined, eval, hk_m, em1, em2, Toolkit.toInt_two, h1, hN, hNF', hk1]
        first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rule27_nondegenerate, Defined, eval, recEnv, hk_m, em1, ek1, Toolkit.toInt_two, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
      obtain ⟨hΦ1, hΦ2⟩ := hΦ
      have hfun : (fun w => eval I (recEnv env (rule27_nondegenerate.integrals.map (·.1)) Φ "x" w) rule27_nondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w + 0 * Φ "I2" w := by
        funext w
        simp [rule27_nondegenerate, eval, recEnv, hk_m, em1, em2, Toolkit.toInt_two, ek1, ek2, hb0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rule27_nondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rule27_nondegenerate, eval, hk_m, em1, em2, Toolkit.toInt_two, hb0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine ((((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).add (hΦ2.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring

theorem rubi23r24Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    AntiderivRecHolds I "x" rule28_nondegenerate.conditions rule28_nondegenerate.body rule28_nondegenerate.result rule28_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rule28_nondegenerate])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rule28_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule28_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule28_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "f" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have gn := hc (.gt (.var "n") (.int 2)) (by simp [rule28_nondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule28_nondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 2 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hjne : j - 1 ≠ 0 := by omega
  have hjk : (j : 𝕜) ≠ 0 := by
    intro h; have := hint j (by omega); rw [h, norm_zero] at this; linarith
  have en1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have en1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule28_nondegenerate.body →
      (env "e" + env "f" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "a" + env "b" * (env "c" + env "d" * w) ^ j) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rule28_nondegenerate, Defined, eval, hk_m, hk0, hk_n, hj0] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨hu0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  rcases eq_or_ne (env "d") 0 with hd | hd0
  · have hNa : I.toInt? (env "a" + env "b" * env "c" ^ j) = some N0 := by simpa [hd] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_n, em1, en1, en1', hj1, h1, hN, hNF', hk1]
      first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rule28_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, em1, ek1, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (recEnv env (rule28_nondegenerate.integrals.map (·.1)) Φ "x" w) rule28_nondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rule28_nondegenerate, eval, recEnv, hk_m, hk_n, em1, en1, en1', ek1, ek2, hd, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rule28_nondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rule28_nondegenerate, eval, hk_m, hk_n, em1, en1, en1', hd, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring
  · have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b" * (env "c" + env "d" * w) ^ j = n := by
      filter_upwards [hF] with w hw
      obtain ⟨-, N, hN, -⟩ := hBody w hw
      exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
    have hdz := Toolkit.eventually_deriv_zero hint (g := fun w => env "a" + env "b" * (env "c" + env "d" * w) ^ j)
      (g' := fun w => env "b" * ((j : 𝕜) * (env "c" + env "d" * w) ^ (j - 1) * env "d"))
      (Eventually.of_forall fun w => by
        have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") w := by
          simpa using ((hasDerivAt_id w).const_mul (env "d")).const_add (env "c")
        exact ((hasDerivAt_zpow j _ (Or.inr (by omega))).comp w hl).const_mul _ |>.const_add _) hev
    have hb0 : env "b" = 0 := by
      obtain ⟨w, hwt, hw⟩ := Toolkit.exists_ne_of_eventually hdz
      have ht := hdz.self_of_nhds
      by_contra hb
      have key : ∀ z, env "c" + env "d" * z = 0 → env "c" + env "d" * z = 0 := by
        intro z hz
        exact hz
      have e1 := key t (by simpa [hb, hd0, hjk, zpow_eq_zero_iff hjne] using ht)
      have e2 := key w (by simpa [hb, hd0, hjk, zpow_eq_zero_iff hjne] using hw)
      apply hwt
      have : env "d" * (w - t) = 0 := by linear_combination e2 - e1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hd0
      · exact sub_eq_zero.1 h
    have hNa : I.toInt? (env "a") = some N0 := by simpa [hb0] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_n, em1, en1, en1', hj1, h1, hN, hNF', hk1]
      first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rule28_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, em1, ek1, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (recEnv env (rule28_nondegenerate.integrals.map (·.1)) Φ "x" w) rule28_nondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rule28_nondegenerate, eval, recEnv, hk_m, hk_n, em1, en1, en1', ek1, ek2, hb0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rule28_nondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rule28_nondegenerate, eval, hk_m, hk_n, em1, en1, en1', hb0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring

theorem rubi23r26Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    AntiderivRecHolds I "x" rule30_nondegenerate.conditions rule30_nondegenerate.body rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rule30_nondegenerate])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rule30_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule30_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule30_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "f" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule30_nondegenerate.body →
      (env "e" + env "f" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "a" + env "b" * (env "c" + env "d" * w)⁻¹) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rule30_nondegenerate, Defined, eval, hk_m, hk0, Toolkit.toInt_neg_one] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨hu0, hc0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  rcases eq_or_ne (env "d") 0 with hd | hd0
  · have hNa : I.toInt? (env "a" + env "b" * (env "c")⁻¹) = some N0 := by simpa [hd] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, em1, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, hc1, hN, hNF', hk1]
      first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [rule30_nondegenerate, Defined, eval, recEnv, hk_m, em1, ek1, h1, hc1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (recEnv env (rule30_nondegenerate.integrals.map (·.1)) Φ "x" w) rule30_nondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rule30_nondegenerate, eval, recEnv, hk_m, em1, ek1, ek2, hd, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rule30_nondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rule30_nondegenerate, eval, hk_m, em1, hd, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring
  · have hgd : HasDerivAt (fun w => env "a" + env "b" * (env "c" + env "d" * w)⁻¹)
        (env "b" * (-(env "d") / (env "c" + env "d" * t) ^ 2)) t := by
      have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      exact ((hl.inv hc0).const_mul _).const_add _
    have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b" * (env "c" + env "d" * w)⁻¹ = n := by
      filter_upwards [hF] with w hw
      obtain ⟨-, -, N, hN, -⟩ := hBody w hw
      exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
    have hb0 : env "b" = 0 := by
      have h0 := Toolkit.deriv_eq_zero_of_eventually hgd (Toolkit.eventually_eq_of_int hint hgd.continuousAt hev)
      simpa [hd0, hc0] using h0
    have hNa : I.toInt? (env "a") = some N0 := by simpa [hb0] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, em1, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, hc1, hN, hNF', hk1]
      first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [rule30_nondegenerate, Defined, eval, recEnv, hk_m, em1, ek1, h1, hc1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (recEnv env (rule30_nondegenerate.integrals.map (·.1)) Φ "x" w) rule30_nondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rule30_nondegenerate, eval, recEnv, hk_m, em1, ek1, ek2, hb0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rule30_nondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rule30_nondegenerate, eval, hk_m, em1, hb0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring

theorem rubi23r35Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    AntiderivRecHolds I "x" rule39_nondegenerate.conditions rule39_nondegenerate.body rule39_nondegenerate.result rule39_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rule39_nondegenerate])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rule39_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule39_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule39_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "h" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have hbc : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule39_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    intro h0; apply h; linear_combination h0
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule39_nondegenerate.body →
      (env "g" + env "h" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rule39_nondegenerate, Defined, eval, hk_m, hk0, Toolkit.toInt_neg_one] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨hu0, hc0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  have hgd : HasDerivAt (fun w => env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹)
      (env "f" * (env "b" * env "c" - env "a" * env "d") / (env "c" + env "d" * t) ^ 2) t := by
    have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hab : HasDerivAt (fun w => env "a" + env "b" * w) (env "b") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    refine (((hab.const_mul (env "f")).mul (hl.inv hc0)).const_add (env "e")).congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp
    ring
  have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹ = n := by
    filter_upwards [hF] with w hw
    obtain ⟨-, -, N, hN, -⟩ := hBody w hw
    exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
  have hf0 : env "f" = 0 := by
    have h0 := Toolkit.deriv_eq_zero_of_eventually hgd (Toolkit.eventually_eq_of_int hint hgd.continuousAt hev)
    simpa [hbc, hc0] using h0
  have hNa : I.toInt? (env "e") = some N0 := by simpa [hf0] using hN0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule39_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
    simp [Defined, eval, hk_m, em1, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, hc1, hN, hNF', hk1]
    first | done | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
    simp [rule39_nondegenerate, Defined, eval, recEnv, hk_m, em1, ek1, h1, hc1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
    first | done | tauto | (trace_state; sorry)
  · simp only [rule39_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval I (recEnv env (rule39_nondegenerate.integrals.map (·.1)) Φ "x" w) rule39_nondegenerate.result) =
        fun w => (env "g" + env "h" * w) ^ (k + 1) * env "F" ^ N0 * (env "h" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
      funext w
      simp [rule39_nondegenerate, eval, recEnv, hk_m, em1, ek1, ek2, hf0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | (field_simp; done) | (field_simp; ring1)
    have hEF : eval I (Function.update env "x" t) rule39_nondegenerate.body = (env "g" + env "h" * t) ^ k * env "F" ^ N0 := by
      simp [rule39_nondegenerate, eval, hk_m, em1, hf0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    rw [hfun, hEF]
    have hl : HasDerivAt (fun w => (env "g" + env "h" * w)) (env "h") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "h")).const_add (env "g")
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
    refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    push_cast
    field_simp
    ring

theorem rule27_nondegenerate_real : rule27_nondegenerate.Holds .real :=
  rubi23r23Nondeg_holds Interp.real Interp.real_lt_rat Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rule27_nondegenerate_complex : rule27_nondegenerate.Holds .complex :=
  rubi23r23Nondeg_holds Interp.complex Interp.complex_lt_rat Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

theorem rule28_nondegenerate_real : rule28_nondegenerate.Holds .real :=
  rubi23r24Nondeg_holds Interp.real Interp.real_lt_rat Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rule28_nondegenerate_complex : rule28_nondegenerate.Holds .complex :=
  rubi23r24Nondeg_holds Interp.complex Interp.complex_lt_rat Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

theorem rule30_nondegenerate_real : rule30_nondegenerate.Holds .real :=
  rubi23r26Nondeg_holds Interp.real Interp.real_lt_rat Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rule30_nondegenerate_complex : rule30_nondegenerate.Holds .complex :=
  rubi23r26Nondeg_holds Interp.complex Interp.complex_lt_rat Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

theorem rule39_nondegenerate_real : rule39_nondegenerate.Holds .real :=
  rubi23r35Nondeg_holds Interp.real Interp.real_lt_rat Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rule39_nondegenerate_complex : rule39_nondegenerate.Holds .complex :=
  rubi23r35Nondeg_holds Interp.complex Interp.complex_lt_rat Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **2.3 #32** with `d ≠ 0`: when `b c = a d`, `(a + b x) / (c + d x) = b / d`. -/
theorem rubi23r32Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule36_nondegenerate.conditions rule36_nondegenerate.body rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule36_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hcnd : env "b" * env "c" + -1 * env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule36_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hX : ∀ w, env "c" + env "d" * w ≠ 0 →
      env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹ = env "e" + env "f" * env "b" * (env "d")⁻¹ := by
    intro w hw
    have hC := mul_inv_cancel₀ hw
    have hdd := mul_inv_cancel₀ hd0
    generalize (env "c" + env "d" * w)⁻¹ = Ci at hC ⊢
    generalize (env "d")⁻¹ = di at hdd ⊢
    linear_combination env "f" * (-(Ci * di) * hcnd - (env "a" + env "b" * w) * Ci * hdd + env "b" * di * hC)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule36_nondegenerate, Defined, eval, hkm] at h
  have h0 := hF.self_of_nhds
  simp [rule36_nondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at h0
  obtain ⟨-, hc0, N, hN, hNF⟩ := h0
  rw [hX t hc0] at hN
  have hD : ∀ w, Defined I (Function.update env "x" w) rule36_nondegenerate.body →
      (k < 0 → env "g" + env "h" * w ≠ 0) := by
    intro w h
    simp [rule36_nondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at h
    exact h.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule36_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, hkm]
    exact hD w hw
  · exact Eventually.of_forall fun w => by
      simp [rule36_nondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, hd0]
      first | exact ⟨N, hN, hNF⟩ | (refine ⟨N, ?_, hNF⟩; simpa using hN)
  · simp only [rule36_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "g" + env "h" * t) ^ k) t := by
      convert hΦ using 1
      simp [eval, hkm]
    have hfun : (fun w => eval I (recEnv env (rule36_nondegenerate.integrals.map (·.1)) Φ "x" w) rule36_nondegenerate.result) =
        fun w => env "F" ^ N * Φ "I1" w := by
      funext w
      simp [rule36_nondegenerate, eval, recEnv, Toolkit.toInt_neg_one]
      first | (left; rfl) | (left; simp) | (left; split <;> simp_all)
    rw [hfun]
    refine (hΦ'.const_mul _).congr_deriv ?_
    simp [rule36_nondegenerate, eval, hkm, Toolkit.toInt_neg_one]
    rw [hX t hc0, hN]
    exact mul_comm _ _

/-- **2.3 #33** with `d ≠ 0`: `e + f (a + b x)/(c + d x) = (d e + b f)/d - f (b c - a d)/(d (c + d x))`. -/
theorem rubi23r33Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule37_nondegenerate.conditions rule37_nondegenerate.body rule37_nondegenerate.result rule37_nondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule37_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hX : ∀ w, env "c" + env "d" * w ≠ 0 →
      (env "d" * env "e" + env "b" * env "f") * (env "d")⁻¹ +
          -1 * env "f" * (env "b" * env "c" + -1 * env "a" * env "d") * (env "d" * (env "c" + env "d" * w))⁻¹ =
        env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹ := by
    intro w hw
    rw [mul_inv]
    have hC := mul_inv_cancel₀ hw
    have hdd := mul_inv_cancel₀ hd0
    generalize (env "c" + env "d" * w)⁻¹ = Ci at hC ⊢
    generalize (env "d")⁻¹ = di at hdd ⊢
    linear_combination env "e" * hdd + env "f" * (-(env "b" * di) * hC + (env "a" + env "b" * w) * Ci * hdd)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule37_nondegenerate, Defined, eval, hkm] at h
  have hD : ∀ w, Defined I (Function.update env "x" w) rule37_nondegenerate.body →
      (k < 0 → env "g" + env "h" * w ≠ 0) ∧ env "c" + env "d" * w ≠ 0 ∧
        ∃ n, I.toInt? (env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) = some n ∧
          (n < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rule37_nondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule37_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, N, hN, hNF⟩ := hD w hw
    rw [← hX w h2] at hN
    simp [Defined, eval, hkm, Toolkit.toInt_neg_one, hd0, h2]
    first | exact ⟨h1, N, hN, hNF⟩ | (refine ⟨h1, N, ?_, hNF⟩; simpa using hN) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule37_nondegenerate, Defined, eval, recEnv]
  · simp only [rule37_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule37_nondegenerate.integrals.map (·.1)) Φ "x" w) rule37_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rule37_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rule37_nondegenerate, eval, hkm, Toolkit.toInt_neg_one]
    have key : (env "d" * env "e" + env "b" * env "f") * (env "d")⁻¹ +
        -(env "f" * (env "b" * env "c" + -(env "a" * env "d")) * ((env "c" + env "d" * t)⁻¹ * (env "d")⁻¹)) =
        env "e" + env "f" * (env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹ := by
      have h := hX t ht.2.1
      rw [mul_inv] at h
      linear_combination h
    left
    rw [key]

theorem rule36_nondegenerate_real : rule36_nondegenerate.Holds .real :=
  rubi23r32Nondeg_holds Interp.real

theorem rule36_nondegenerate_complex : rule36_nondegenerate.Holds .complex :=
  rubi23r32Nondeg_holds Interp.complex

theorem rule37_nondegenerate_real : rule37_nondegenerate.Holds .real :=
  rubi23r33Nondeg_holds Interp.real

theorem rule37_nondegenerate_complex : rule37_nondegenerate.Holds .complex :=
  rubi23r33Nondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S2_3.rule36 _root_.OSR.Rubi.S2_3.rule37
  _root_.OSR.Rubi.S2_3.rule12_listRule11
  _root_.OSR.Rubi.S2_3.rule27_listRule23 _root_.OSR.Rubi.S2_3.rule28_listRule24 _root_.OSR.Rubi.S2_3.rule30
  _root_.OSR.Rubi.S2_3.rule39 _root_.OSR.Rubi.S2_3.rule41 _root_.OSR.Rubi.S2_3.rule65
  _root_.OSR.Rubi.S2_3.rule83
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #32: `(a + b x) / (c + d x)` is constant when `b c = a d`. -/
theorem rubi23r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions
      rule36_nondegenerate.body
      rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule36_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hr, hd⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_of_closed_neg_one h
  have e1 (x : 𝕜) (h : c + d * x ≠ 0) :
      e + f * (a + b * x) * (c + d * x)⁻¹ = e + f * b * d⁻¹ := by
    have h2 : (a + b * x) * (c + d * x)⁻¹ = b * d⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h hd]
      linear_combination -hr
    rw [mul_assoc, h2, mul_assoc]
  have hC0 := ne t hC.self_of_nhds
  have hU0 := hU.self_of_nhds
  rw [e1 t hC0] at hU0 ⊢
  refine ⟨hX, fun Φ h1 => ⟨⟨Or.inl hd, hU0⟩, ?_⟩⟩
  exact (h1.const_mul _).congr_deriv (mul_comm _ _)

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real :=
  rubi23r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF .complex :=
  rubi23r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #33: `(a + b x) / (c + d x) = b / d - (b c - a d) / (d (c + d x))`. -/
theorem rubi23r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule37_nondegenerate.conditions
      rule37_nondegenerate.body
      rule37_nondegenerate.result rule37_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule37_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, hd⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_of_closed_neg_one h
  have e1 (x : 𝕜) (h : c + d * x ≠ 0) : e + f * (a + b * x) * (c + d * x)⁻¹ =
      (d * e + b * f) * d⁻¹ + -(f * (b * c + -(a * d)) * (d * (c + d * x))⁻¹) := by
    generalize hz : c + d * x = z at *
    field_simp
    subst hz
    ring
  refine ⟨⟨hX, ⟨Or.inl hd, hC.mono fun x h => Or.inl ⟨hd, ne x h⟩⟩,
    (hC.and hU).mono fun x h => e1 x (ne x h.1) ▸ h.2⟩, fun Φ h1 => ?_⟩
  rw [e1 t (ne t hC.self_of_nhds)]
  exact h1

theorem rule37_nondegenerate_fractional_real : rule37_nondegenerate.HoldsF .real :=
  rubi23r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule37_nondegenerate_fractional_complex : rule37_nondegenerate.HoldsF .complex :=
  rubi23r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #23: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^2)`. -/
theorem rubi23r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    AntiderivRecHoldsF I P "x" rule27_nondegenerate.conditions
      rule27_nondegenerate.body
      rule27_nondegenerate.result rule27_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule27_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hm, hf⟩, -, hF0⟩ := hcs
  obtain ⟨hX, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hf0 : f ≠ 0 := fun h => hf (by rw [h]; ring)
  refine ⟨⟨⟨hXi, hU⟩, hX.mono fun x h => K.defined_add_two h, hU⟩, fun Φ h1 h2 =>
    ⟨⟨⟨⟨hXi, hU⟩, Or.inl ⟨hm, hf⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine hXi.self_of_nhds).const_mul f).mul (Toolkit.hasDerivAt_expo hD
    (((Toolkit.hasDerivAt_square c d t).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_two m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize hz : e + f * t = z at hX0 ⊢
  field_simp
  subst hz
  push_cast
  ring

theorem rule27_nondegenerate_fractional_real : rule27_nondegenerate.HoldsF .real :=
  rubi23r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_expo

theorem rule27_nondegenerate_fractional_complex : rule27_nondegenerate.HoldsF .complex :=
  rubi23r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_expo

omit [CharZero 𝕜] in
/-- #24: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^n)`. -/
theorem rubi23r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions
      rule28_nondegenerate.body
      rule28_nondegenerate.result rule28_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule28_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hC.mono fun x h => K.defined_add_neg_one h⟩, hC, hU⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl ⟨hf, hm⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine hXi.self_of_nhds).mul (Toolkit.hasDerivAt_expo hD
    (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one n hC0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize P.pow (c + d * t) n = W
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real :=
  rubi23r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_expo

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF .complex :=
  rubi23r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_expo

omit [CharZero 𝕜] in
/-- #26: raising the exponent of `e + f x` beside `F^(a + b / (c + d x))`. -/
theorem rubi23r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body
      rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_of_closed_neg_one h
  have hC0 := ne t hC.self_of_nhds
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl ⟨hf, hm⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine hXi.self_of_nhds).mul (Toolkit.hasDerivAt_expo hD
    ((((Toolkit.hasDerivAt_linear_of c d t).inv hC0).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real :=
  rubi23r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_expo

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF .complex :=
  rubi23r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_expo

omit [CharZero 𝕜] in
/-- #35: raising the exponent of `g + h x` beside `F^(e + f (a + b x) / (c + d x))`. -/
theorem rubi23r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions
      rule39_nondegenerate.body
      rule39_nondegenerate.result rule39_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule39_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_of_closed_neg_one h
  have hC0 := ne t hC.self_of_nhds
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl ⟨hf, hm⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine hXi.self_of_nhds).mul (Toolkit.hasDerivAt_expo hD
    ((((Toolkit.hasDerivAt_linear_of a b t).const_mul f).mul
      ((Toolkit.hasDerivAt_linear_of c d t).inv hC0)).const_add e))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (g + h * t) m = V
  generalize g + h * t = z at hX0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hw
  ring

theorem rule39_nondegenerate_fractional_real : rule39_nondegenerate.HoldsF .real :=
  rubi23r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_expo

theorem rule39_nondegenerate_fractional_complex : rule39_nondegenerate.HoldsF .complex :=
  rubi23r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_expo

/-- #37: completing the square in `F^(a + b x + c x^2)`. -/
theorem rubi23r37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (rigid : ∀ (F : 𝕜) (q : 𝕜 → 𝕜) (t : 𝕜), ContinuousAt q t →
      (∀ᶠ v in 𝓝 t, P.powDefined F (q v)) →
        (I.lnDefined F ∧ ∀ p, P.powDefined F p) ∨ ∀ᶠ v in 𝓝 t, q v = q t)
    (laws : ∀ F : 𝕜, (I.lnDefined F → F ≠ 0 ∧ (∀ p, P.pow F p ≠ 0) ∧
      (∀ (s : 𝕜) (k : ℤ), P.pow F (s * k) = P.pow F s ^ k) ∧
      ∀ G, I.lnDefined G → ∀ p q r, q * I.ln G = r * I.ln F →
        P.pow G (p + q) = P.pow G p * P.pow F r) ∧
      ∀ p, P.powDefined F p → P.powDefined F (-p)) :
    AntiderivRecHoldsF I P "x" rule41_nondegenerate.conditions
      rule41_nondegenerate.body
      rule41_nondegenerate.result rule41_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule41_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hL, hp⟩ := (rigid F (fun v => a + b * v + c * v ^ 2) t (by fun_prop) hF).resolve_right
    fun h => hcs (Toolkit.quadratic_rigid h)
  refine ⟨⟨Or.inl hcs, Eventually.of_forall fun x => hp _⟩, fun Φ h1 =>
    ⟨⟨Or.inl hcs, hp _⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [← ((laws F).1 hL).2.2.2 F hL _ _ _ rfl]
  congr 1
  field_simp
  ring

theorem rule41_nondegenerate_fractional_real : rule41_nondegenerate.HoldsF .real :=
  rubi23r37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_rigid real_laws

theorem rule41_nondegenerate_fractional_complex : rule41_nondegenerate.HoldsF .complex :=
  rubi23r37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_rigid
    complex_laws

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #27: rewriting as the same integral. -/
theorem rubi23r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions
      rule31.body rule31.result
      rule31.integrals := by
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule31_fractional_real : rule31.HoldsF .real :=
  rubi23r27_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule31_fractional_complex : rule31.HoldsF .complex :=
  rubi23r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #46: rewriting as the same integral. -/
theorem rubi23r46_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule50.conditions
      rule50.body rule50.result
      rule50.integrals := by
  intro env _ t hF
  simp [rule50, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "m" = m at *
  simp only [K.pow_two] at *
  tauto

theorem rule50_fractional_real : rule50.HoldsF .real :=
  rubi23r46_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule50_fractional_complex : rule50.HoldsF .complex :=
  rubi23r46_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi23r25` with the condition `f ≠ 0`. -/
def rule29_nondegenerate : CRule :=
  { rule29 with
    id := rule29.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #25: splitting into two integrals. -/
theorem rubi23r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions
      rule29_nondegenerate.body
        rule29_nondegenerate.result
      rule29_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule29_nondegenerate, rule29, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_of_closed_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∧ ¬e + f * x = 0 ∨ P.powDefined
    ((c + d * x) * (e + f * x)) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_of_closed_neg_one hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_of_closed_neg_one hbc
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize P.pow F (a + b * (c + d * t)⁻¹) = W1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : d * e + -(c * f) = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rule29_nondegenerate_fractional_real : rule29_nondegenerate.HoldsF .real
  :=
  rubi23r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule29_nondegenerate_fractional_complex : rule29_nondegenerate.HoldsF
  .complex :=
  rubi23r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi23r34` with the condition `h ≠ 0`. -/
def rule38_nondegenerate : CRule :=
  { rule38 with
    id := rule38.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0)] ++ [.ne (.var "h") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #34: splitting into two integrals. -/
theorem rubi23r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule38_nondegenerate.conditions
      rule38_nondegenerate.body
        rule38_nondegenerate.result
      rule38_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule38_nondegenerate, rule38, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_of_closed_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∧ ¬g + h * x = 0 ∨ P.powDefined
    ((c + d * x) * (g + h * x)) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_of_closed_neg_one hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_of_closed_neg_one hbc
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize P.pow F (e + f * (a + b * t) * (c + d * t)⁻¹) = W1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : g + h * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : d * g + -(c * h) = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3
  grind

theorem rule38_nondegenerate_fractional_real : rule38_nondegenerate.HoldsF .real
  :=
  rubi23r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule38_nondegenerate_fractional_complex : rule38_nondegenerate.HoldsF
  .complex :=
  rubi23r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule42_fractional_real : rule42.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule42_fractional_complex : rule42.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule26_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.reduction_exp (derivative% rule26) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, -, Ho1, Ho2, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := e + f * x) (e := m + -1 * 1) (r := P.pow (e + f * x) m * (e + f
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := m + -1 * 1 + -1) (r := P.pow (e + f * x) m * ((e + f
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := m + -1 * 2) (r := P.pow (e + f * x) m * ((e + f
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : b * d ^ 2 ≠ 0 := by
    rw [show b * d ^ 2 = b * d ^ 2 by ring]
    exact mul_ne_zero (H3) (pow_ne_zero _ H4)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a + b * c ^ 2) (2 * b * c * d) (b * d ^ 2) x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H5))
  have hn3 : 2 * b * d ^ 2 * I.ln F ≠ 0 := by
    rw [show 2 * b * d ^ 2 * I.ln F = 2 * b * I.ln F * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn2)) (pow_ne_zero _ H4)
  refine ⟨⟨⟨hp1.1, H7⟩, hp3.1, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, hb1, hn3⟩, H4⟩, hb1, hn3⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ?_⟩
  have hx1 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (e + f * x) m = X1 at *
  generalize P.pow F (a + b * (c + d * x) ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule26_fractional_real : rule26.HoldsF .real := rule26_reduction Laws.real (.real .none)

theorem rule26_fractional_complex : rule26.HoldsF .complex := rule26_reduction Laws.complex
    (.complex .none)

theorem rule44_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  refine L.reduction_exp (derivative% rule44) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule44, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H4))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hb1, hn2⟩, hb1, hn2⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule44_fractional_real : rule44.HoldsF .real := rule44_reduction Laws.real (.real .none)

theorem rule44_fractional_complex : rule44.HoldsF .complex := rule44_reduction Laws.complex
    (.complex .none)

theorem rule44_listRule40_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule44_listRule40.conditions rule44_listRule40.body
        rule44_listRule40.result rule44_listRule40.integrals := by
  refine L.reduction_exp (derivative% rule44_listRule40) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule44_listRule40, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth,
    ExpSmooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H4))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hb1, hn2⟩, hb1, hn2⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule44_listRule40_fractional_real : rule44_listRule40.HoldsF .real :=
    rule44_listRule40_reduction Laws.real (.real .none)

theorem rule44_listRule40_fractional_complex : rule44_listRule40.HoldsF .complex :=
    rule44_listRule40_reduction Laws.complex (.complex .none)

theorem rule46_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.reduction_exp (derivative% rule46) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule46, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e
      * x) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn3 : e ^ 2 * (m + 1) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) = (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hn2⟩, hb1, hn3⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule46_fractional_real : rule46.HoldsF .real := rule46_reduction Laws.real .real
    (.real .none)

theorem rule46_fractional_complex : rule46.HoldsF .complex :=
    rule46_reduction Laws.complex .complex (.complex .none)

theorem rule46_listRule42_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule46_listRule42.conditions rule46_listRule42.body
        rule46_listRule42.result rule46_listRule42.integrals := by
  refine L.reduction_exp (derivative% rule46_listRule42) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule46_listRule42, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth,
    ExpSmooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e
      * x) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn3 : e ^ 2 * (m + 1) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) = (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hn2⟩, hb1, hn3⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule46_listRule42_fractional_real : rule46_listRule42.HoldsF .real :=
    rule46_listRule42_reduction Laws.real .real (.real .none)

theorem rule46_listRule42_fractional_complex : rule46_listRule42.HoldsF .complex :=
    rule46_listRule42_reduction Laws.complex .complex (.complex .none)

theorem rule47_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals := by
  refine L.reduction_exp (derivative% rule47) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule47, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "F" = F, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨hb1, hb1p⟩ := K.defined F a b c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv) (Or.inr H4)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H5))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨hF, ⟨⟨⟨hF, hb1, hn2⟩, mul_ne_zero (by norm_num) (H4)⟩, fun h => absurd h (by decide),
      ⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      ?_⟩
  generalize P.pow F (a + b * x + c * x ^ 2) = X1 at *
  generalize I.ln F = X2 at *
  field_simp
  ring

theorem rule47_fractional_real : rule47.HoldsF .real := rule47_reduction Laws.real (.real .none)

theorem rule47_fractional_complex : rule47.HoldsF .complex := rule47_reduction Laws.complex
    (.complex .none)

theorem rule48_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.reduction_exp (derivative% rule48) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule48, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F a b c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H4)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H5))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨⟨hp1.1, H7⟩, hp3.1, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, hb1, hn2⟩, mul_ne_zero (by norm_num) (H4)⟩,
      hb1, hn2⟩, ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + b * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule48_fractional_real : rule48.HoldsF .real := rule48_reduction Laws.real (.real .none)

theorem rule48_fractional_complex : rule48.HoldsF .complex := rule48_reduction Laws.complex
    (.complex .none)

theorem rule49_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule49.conditions rule49.body rule49.result rule49.integrals := by
  refine L.reduction_exp (derivative% rule49) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule49, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e
      * x) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  obtain ⟨hb1, hb1p⟩ := K.defined F a b c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H4)
  have hn3 : e ^ 2 * (m + 1) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) = (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hp1.1, H7⟩, hp3.1, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, hn2⟩, hb1, hn3⟩, hb1, hn3⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + b * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule49_fractional_real : rule49.HoldsF .real := rule49_reduction Laws.real .real
    (.real .none)

theorem rule49_fractional_complex : rule49.HoldsF .complex :=
    rule49_reduction Laws.complex .complex (.complex .none)

end

end OSR.Rubi.S2_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S2_3.rule29_fractional_complex : OSR.Rubi.S2_3.rule29.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S2_3.rule29_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule29, OSR.Rubi.S2_3.rule29_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule29_nondegenerate_fractional_complex

theorem OSR.Rubi.S2_3.rule29_fractional_real : OSR.Rubi.S2_3.rule29.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S2_3.rule29_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule29, OSR.Rubi.S2_3.rule29_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule29_nondegenerate_fractional_real

theorem OSR.Rubi.S2_3.rule36_complex : OSR.Rubi.S2_3.rule36.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S2_3.rule36_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule36, OSR.Rubi.S2_3.rule36_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule36_nondegenerate_complex

theorem OSR.Rubi.S2_3.rule36_fractional_complex : OSR.Rubi.S2_3.rule36.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S2_3.rule36_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule36, OSR.Rubi.S2_3.rule36_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule36_nondegenerate_fractional_complex

theorem OSR.Rubi.S2_3.rule36_fractional_real : OSR.Rubi.S2_3.rule36.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S2_3.rule36_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule36, OSR.Rubi.S2_3.rule36_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule36_nondegenerate_fractional_real

theorem OSR.Rubi.S2_3.rule36_real : OSR.Rubi.S2_3.rule36.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S2_3.rule36_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule36, OSR.Rubi.S2_3.rule36_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule36_nondegenerate_real

theorem OSR.Rubi.S2_3.rule37_fractional_complex : OSR.Rubi.S2_3.rule37.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S2_3.rule37_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule37, OSR.Rubi.S2_3.rule37_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule37_nondegenerate_fractional_complex

theorem OSR.Rubi.S2_3.rule37_fractional_real : OSR.Rubi.S2_3.rule37.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S2_3.rule37_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule37, OSR.Rubi.S2_3.rule37_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule37_nondegenerate_fractional_real

theorem OSR.Rubi.S2_3.rule38_fractional_complex : OSR.Rubi.S2_3.rule38.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S2_3.rule38_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule38, OSR.Rubi.S2_3.rule38_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule38_nondegenerate_fractional_complex

theorem OSR.Rubi.S2_3.rule38_fractional_real : OSR.Rubi.S2_3.rule38.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S2_3.rule38_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_3.rule38, OSR.Rubi.S2_3.rule38_nondegenerate]) (by simp)
    OSR.Rubi.S2_3.rule38_nondegenerate_fractional_real

theorem OSR.Rubi.S2_3.rule41_fractional_complex : OSR.Rubi.S2_3.rule41.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S2_3.rule41_nondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S2_3.rule41, OSR.Rubi.S2_3.rule41_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S2_3.rule41])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S2_3.rule41_nondegenerate_fractional_complex

theorem OSR.Rubi.S2_3.rule41_fractional_real : OSR.Rubi.S2_3.rule41.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S2_3.rule41_nondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S2_3.rule41, OSR.Rubi.S2_3.rule41_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S2_3.rule41])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S2_3.rule41_nondegenerate_fractional_real
