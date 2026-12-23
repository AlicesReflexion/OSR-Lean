module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_7_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_6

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
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

/-- Over ℂ, a square root defined near `t` (radicand off the negative reals or zero) has its
radicand off the cut at `t` unless the radicand has a double zero there: a radicand with a
simple zero at `t` takes negative real values arbitrarily close to `t`. -/
theorem slitPlane_of_eventually {u : ℂ → ℂ} {u' t : ℂ} (hu : HasStrictDerivAt u u' t)
    (h : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = 0) (h0 : u t = 0 → u' ≠ 0) :
    u t ∈ Complex.slitPlane := by
  rcases h.self_of_nhds with hs | hz
  · exact hs
  · exfalso
    have hmap := hu.map_nhds_eq (h0 hz)
    have h' : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = 0 := by
      rw [← hmap]; exact Filter.eventually_map.2 h
    rw [hz] at h'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h'
    have hw := hball (y := ((-(ε / 2) : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rcases hw with hw | hw
    · rw [Complex.mem_slitPlane_iff] at hw
      simp at hw
      linarith
    · have : (-(ε / 2) : ℝ) = 0 := by exact_mod_cast hw
      linarith

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_6_r19 with non-degeneracy conditions (numerically checked) -/
def rule22_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r19_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 10605
  description := "RUBI 4.7.6 #19"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:19" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#19"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_6_r21 with non-degeneracy conditions (numerically checked) -/
def rule24_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r21_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 10607
  description := "RUBI 4.7.6 #21"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:21" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#21"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_6_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r9_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 10609
  description := "RUBI 4.7.6 #9"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:9" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#9"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_6_r18 with non-degeneracy conditions (numerically checked) -/
def rule21_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r18_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 10604
  description := "RUBI 4.7.6 #18"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:18" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#18"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_6_r20 with non-degeneracy conditions (numerically checked) -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r20_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 10606
  description := "RUBI 4.7.6 #20"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:20" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#20"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_6_r8 with non-degeneracy conditions (numerically checked) -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r8_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9524
  description := "RUBI 4.7.6 #8"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:8" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#8"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_6_r6 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r6_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "m", "p"]
  conditions := [.eq (.var "p") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 9523
  description := "RUBI 4.7.6 #6"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:6" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#6"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_6_r7 with non-degeneracy conditions (numerically checked) -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r7_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "m", "p"]
  conditions := [.eq (.var "p") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 10608
  description := "RUBI 4.7.6 #7"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:7" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#7"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_4_7_6_r16 with NeQ[Multiply[b, d, Add[n, 1]], 0] (numerically checked) -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r16_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9013
  description := "rubi_4_7_6_r16 with NeQ[Multiply[b, d, Add[n, 1]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:16" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#16"

/-- rubi_4_7_6_r2 with NeQ[Multiply[b, Add[n, 1]], 0] (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9026
  description := "rubi_4_7_6_r2 with NeQ[Multiply[b, Add[n, 1]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:2" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#2"

/-- rubi_4_7_6_r1 with NeQ[Multiply[b, Add[n, 1]], 0] (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9038
  description := "rubi_4_7_6_r1 with NeQ[Multiply[b, Add[n, 1]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:1" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#1"

/-- rubi_4_7_6_r17 with NeQ[Multiply[b, d, Add[n, 1]], 0] (numerically checked) -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_4_7_6_r17_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9118
  description := "rubi_4_7_6_r17 with NeQ[Multiply[b, d, Add[n, 1]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:17" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#17"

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

theorem rule10_real : rule10.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule10.conditions rule10.body rule10.result rule10.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule10, Defined, eval, Interp.real, hk_m] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule10, Defined, eval, Interp.real, hk_m, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rule10])
    simp [Cond.Holds, Defined, eval, Interp.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rule10])
    simp [Cond.Holds, Defined, eval, Interp.real, im1] at h2
    have := (intValue?_eq _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity) | (trace_state; sorry)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule10, Defined, eval, Interp.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, Fn.sec, Fn.csc, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [Fn.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule10, Defined, eval, recEnv]
  · simp only [rule10, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule10, Defined, eval, Interp.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, Fn.sec, Fn.csc, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
    have hB : Real.cos (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto | (trace_state; sorry)
    rw [show Real.tan (env "a" + env "b" * t) ^ kp = Real.tan (env "a" + env "b" * t) ^ (kp - 2) * Real.tan (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.tan (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.tan_eq_sin_div_cos] at ⊢
    try generalize Real.cos (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sin (env "a" + env "b" * t) = S at *
    generalize Real.cos (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q) * hrel

theorem rule11_real : rule11.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule11.conditions rule11.body rule11.result rule11.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule11, Defined, eval, Interp.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule11, Defined, eval, Interp.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule11, Defined, eval, Interp.real, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rule11])
    simp [Cond.Holds, Defined, eval, Interp.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rule11])
    simp [Cond.Holds, Defined, eval, Interp.real, im1] at h2
    have := (intValue?_eq _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity) | (trace_state; sorry)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule11, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule11, Defined, eval, Interp.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, Fn.sec, Fn.csc, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [Fn.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule11, Defined, eval, recEnv]
  · simp only [rule11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule11, Defined, eval, Interp.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, Fn.sec, Fn.csc, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
    have hB : Real.cos (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto | (trace_state; sorry)
    rw [show Real.tan (env "a" + env "b" * t) ^ kp = Real.tan (env "a" + env "b" * t) ^ (kp - 2) * Real.tan (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.tan (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.tan_eq_sin_div_cos] at ⊢
    try generalize Real.cos (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sin (env "a" + env "b" * t) = S at *
    generalize Real.cos (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q/P) * hrel

theorem rule12_real : rule12.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule12.conditions rule12.body rule12.result rule12.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule12, Defined, eval, Interp.real, hk_m] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule12, Defined, eval, Interp.real, hk_m, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rule12])
    simp [Cond.Holds, Defined, eval, Interp.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rule12])
    simp [Cond.Holds, Defined, eval, Interp.real, im1] at h2
    have := (intValue?_eq _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity) | (trace_state; sorry)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule12, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule12, Defined, eval, Interp.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, Fn.sec, Fn.csc, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [Fn.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule12, Defined, eval, recEnv]
  · simp only [rule12, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule12, Defined, eval, Interp.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, Fn.sec, Fn.csc, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
    have hB : Real.sin (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto | (trace_state; sorry)
    rw [show Real.cot (env "a" + env "b" * t) ^ kp = Real.cot (env "a" + env "b" * t) ^ (kp - 2) * Real.cot (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.cot (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.cot_eq_cos_div_sin] at ⊢
    try generalize Real.sin (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sin (env "a" + env "b" * t) = S at *
    generalize Real.cos (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q) * hrel

theorem rule13_real : rule13.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule13.conditions rule13.body rule13.result rule13.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule13, Defined, eval, Interp.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule13, Defined, eval, Interp.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule13, Defined, eval, Interp.real, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rule13])
    simp [Cond.Holds, Defined, eval, Interp.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rule13])
    simp [Cond.Holds, Defined, eval, Interp.real, im1] at h2
    have := (intValue?_eq _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity) | (trace_state; sorry)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule13, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule13, Defined, eval, Interp.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, Fn.sec, Fn.csc, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [Fn.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule13, Defined, eval, recEnv]
  · simp only [rule13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule13, Defined, eval, Interp.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, Fn.sec, Fn.csc, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
    have hB : Real.sin (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto | (trace_state; sorry)
    rw [show Real.cot (env "a" + env "b" * t) ^ kp = Real.cot (env "a" + env "b" * t) ^ (kp - 2) * Real.cot (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.cot (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.cot_eq_cos_div_sin] at ⊢
    try generalize Real.sin (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sin (env "a" + env "b" * t) = S at *
    generalize Real.cos (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q/P) * hrel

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

/-- **4.7.6 #1** with `b (n + 1) ≠ 0` and `m > 0`.** -/
theorem rubi476r1Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule1_nondegenerate.conditions rule1_nondegenerate.body rule1_nondegenerate.result rule1_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * (env "n" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [rule1_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_m
    rw [h_m] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule1_nondegenerate.body → (j < 0 → I.sin (env "a" + env "b" * w) ≠ 0) := by
    intro w h
    simp [rule1_nondegenerate, Defined, eval, hk_m, hk_n] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2]
    first | exact ⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule1_nondegenerate, Defined, eval, recEnv, hk_m, e2, Toolkit.toInt_neg_one]
    first | exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, hW'⟩ | (trace_state; sorry)
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (k - 1) * I.sin (env "a" + env "b" * t) ^ (j + 1)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2]
    have hEF : eval I (Function.update env "x" t) rule1_nondegenerate.body = (env "c" + env "d" * t) ^ k * I.cos (env "a" + env "b" * t) * I.sin (env "a" + env "b" * t) ^ j := by
      simp [rule1_nondegenerate, eval, hk_m, hk_n]
      try ring
    set u := (env "b" * (env "n" + 1))⁻¹ with hu_def
    have hU : (env "b" * (env "n" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule1_nondegenerate.integrals.map (·.1)) Φ "x" w) rule1_nondegenerate.result) =
        fun w => 1 * (env "c" + env "d" * w) ^ k * I.sin (env "a" + env "b" * w) ^ (j + 1) * u + -1 * env "d" * env "m" * u * Φ "I1" w := by
      funext w
      simp [rule1_nondegenerate, eval, recEnv, hk_m, e2, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hG1 : I.sin (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hG0 : I.sin (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hlinE : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      have := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hlinA : HasDerivAt (fun w => (env "a" + env "b" * w)) (env "b") t := by
      have := ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hGd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w)) (I.cos (env "a" + env "b" * t) * env "b") t := by
      have := HasDerivAt.comp t (hs _) hlinA
      convert this using 1 <;> first | rfl | ring1 | (funext w; rfl)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlinE).const_mul (1)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hG1) hGd)).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hP : (env "c" + env "d" * t) ^ k = (env "c" + env "d" * t) ^ (k - 1) * (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hP, Toolkit.zpow_add_one_of _ _ hG0]
    generalize (env "c" + env "d" * t) ^ (k - 1) = P
    generalize I.sin (env "a" + env "b" * t) ^ j = Y
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (P * Y * (env "c" + env "d" * t) * I.cos (env "a" + env "b" * t)) * hU

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real :=
  rubi476r1Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex :=
  rubi476r1Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.7.6 #2** with `b (n + 1) ≠ 0` and `m > 0`.** -/
theorem rubi476r2Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * (env "n" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [rule2_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_m
    rw [h_m] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule2_nondegenerate.body → (j < 0 → I.cos (env "a" + env "b" * w) ≠ 0) := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, hk_m, hk_n] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2]
    first | exact ⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule2_nondegenerate, Defined, eval, recEnv, hk_m, e2, Toolkit.toInt_neg_one]
    first | exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, hW'⟩ | (trace_state; sorry)
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (k - 1) * I.cos (env "a" + env "b" * t) ^ (j + 1)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2]
    have hEF : eval I (Function.update env "x" t) rule2_nondegenerate.body = (env "c" + env "d" * t) ^ k * I.sin (env "a" + env "b" * t) * I.cos (env "a" + env "b" * t) ^ j := by
      simp [rule2_nondegenerate, eval, hk_m, hk_n]
      try ring
    set u := (env "b" * (env "n" + 1))⁻¹ with hu_def
    have hU : (env "b" * (env "n" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ "x" w) rule2_nondegenerate.result) =
        fun w => (-1) * (env "c" + env "d" * w) ^ k * I.cos (env "a" + env "b" * w) ^ (j + 1) * u + env "d" * env "m" * u * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, hk_m, e2, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hG1 : I.cos (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hG0 : I.cos (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hlinE : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      have := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hlinA : HasDerivAt (fun w => (env "a" + env "b" * w)) (env "b") t := by
      have := ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hGd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w)) (-I.sin (env "a" + env "b" * t) * env "b") t := by
      have := HasDerivAt.comp t (hcs _) hlinA
      convert this using 1 <;> first | rfl | ring1 | (funext w; rfl)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlinE).const_mul ((-1))).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hG1) hGd)).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hP : (env "c" + env "d" * t) ^ k = (env "c" + env "d" * t) ^ (k - 1) * (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hP, Toolkit.zpow_add_one_of _ _ hG0]
    generalize (env "c" + env "d" * t) ^ (k - 1) = P
    generalize I.cos (env "a" + env "b" * t) ^ j = Y
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (P * Y * (env "c" + env "d" * t) * I.sin (env "a" + env "b" * t)) * hU

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real :=
  rubi476r2Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex :=
  rubi476r2Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.7.6 #16** with `b d (n + 1) ≠ 0` and `m > 0`.** -/
theorem rubi476r16Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule19_nondegenerate.conditions rule19_nondegenerate.body rule19_nondegenerate.result rule19_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "d" * (env "n" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule19_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [rule19_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_m
    rw [h_m] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule19_nondegenerate.body → (j < 0 → (env "a" + env "b" * I.sin (env "c" + env "d" * w)) ≠ 0) := by
    intro w h
    simp [rule19_nondegenerate, Defined, eval, hk_m, hk_n] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2]
    first | exact ⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule19_nondegenerate, Defined, eval, recEnv, hk_m, e2, Toolkit.toInt_neg_one]
    first | exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, hW'⟩ | (trace_state; sorry)
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ^ (j + 1)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2]
    have hEF : eval I (Function.update env "x" t) rule19_nondegenerate.body = (env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) * (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ^ j := by
      simp [rule19_nondegenerate, eval, hk_m, hk_n]
      try ring
    set u := (env "b" * env "d" * (env "n" + 1))⁻¹ with hu_def
    have hU : (env "b" * env "d" * (env "n" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule19_nondegenerate.integrals.map (·.1)) Φ "x" w) rule19_nondegenerate.result) =
        fun w => 1 * (env "e" + env "f" * w) ^ k * (env "a" + env "b" * I.sin (env "c" + env "d" * w)) ^ (j + 1) * u + -1 * env "f" * env "m" * u * Φ "I1" w := by
      funext w
      simp [rule19_nondegenerate, eval, recEnv, hk_m, e2, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hG1 : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hG0 : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hlinE : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hlinA : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      have := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hGd : HasDerivAt (fun w => (env "a" + env "b" * I.sin (env "c" + env "d" * w))) (env "b" * (I.cos (env "c" + env "d" * t) * env "d")) t := by
      have := (HasDerivAt.comp t (hs _) hlinA).const_mul (env "b") |>.const_add (env "a")
      convert this using 1 <;> first | rfl | ring1 | (funext w; rfl)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlinE).const_mul (1)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hG1) hGd)).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hP : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hP, Toolkit.zpow_add_one_of _ _ hG0]
    generalize (env "e" + env "f" * t) ^ (k - 1) = P
    generalize (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ^ j = Y
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (P * Y * (env "e" + env "f" * t) * I.cos (env "c" + env "d" * t)) * hU

theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real :=
  rubi476r16Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule19_nondegenerate_complex : rule19_nondegenerate.Holds .complex :=
  rubi476r16Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.7.6 #17** with `b d (n + 1) ≠ 0` and `m > 0`.** -/
theorem rubi476r17Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule20_nondegenerate.conditions rule20_nondegenerate.body rule20_nondegenerate.result rule20_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "d" * (env "n" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule20_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [rule20_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20_nondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_m
    rw [h_m] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule20_nondegenerate.body → (j < 0 → (env "a" + env "b" * I.cos (env "c" + env "d" * w)) ≠ 0) := by
    intro w h
    simp [rule20_nondegenerate, Defined, eval, hk_m, hk_n] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2]
    first | exact ⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule20_nondegenerate, Defined, eval, recEnv, hk_m, e2, Toolkit.toInt_neg_one]
    first | exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, hW'⟩ | (trace_state; sorry)
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ^ (j + 1)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2]
    have hEF : eval I (Function.update env "x" t) rule20_nondegenerate.body = (env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) * (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ^ j := by
      simp [rule20_nondegenerate, eval, hk_m, hk_n]
      try ring
    set u := (env "b" * env "d" * (env "n" + 1))⁻¹ with hu_def
    have hU : (env "b" * env "d" * (env "n" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule20_nondegenerate.integrals.map (·.1)) Φ "x" w) rule20_nondegenerate.result) =
        fun w => (-1) * (env "e" + env "f" * w) ^ k * (env "a" + env "b" * I.cos (env "c" + env "d" * w)) ^ (j + 1) * u + env "f" * env "m" * u * Φ "I1" w := by
      funext w
      simp [rule20_nondegenerate, eval, recEnv, hk_m, e2, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hG1 : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hG0 : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hlinE : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hlinA : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      have := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hGd : HasDerivAt (fun w => (env "a" + env "b" * I.cos (env "c" + env "d" * w))) (env "b" * (-I.sin (env "c" + env "d" * t) * env "d")) t := by
      have := (HasDerivAt.comp t (hcs _) hlinA).const_mul (env "b") |>.const_add (env "a")
      convert this using 1 <;> first | rfl | ring1 | (funext w; rfl)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlinE).const_mul ((-1))).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hG1) hGd)).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hP : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hP, Toolkit.zpow_add_one_of _ _ hG0]
    generalize (env "e" + env "f" * t) ^ (k - 1) = P
    generalize (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ^ j = Y
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (P * Y * (env "e" + env "f" * t) * I.sin (env "c" + env "d" * t)) * hU

theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real :=
  rubi476r17Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule20_nondegenerate_complex : rule20_nondegenerate.Holds .complex :=
  rubi476r17Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.7.6 #14: `csc θ sec θ = 2 csc (2 θ)`. -/
theorem rule16_fractional_real : rule16.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule16.conditions
    rule16.body rule16.result
      rule16.integrals
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [Toolkit.real_powDefined_iff] at *
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (Interp.real.toInt?_eq _ _).1 hk
  have hz : ∀ u : ℝ, PowerExt.real.pow u (k : ℝ) = u ^ k := fun u => Real.rpow_intCast u k
  have hs : ∀ x : ℝ, Real.sin (2 * a + 2 * b * x) =
      2 * Real.sin (a + b * x) * Real.cos (a + b * x) := by
    intro x
    rw [← Real.sin_two_mul]
    ring_nf
  have hn : ∀ᶠ x in 𝓝 t, Real.sin (2 * a + 2 * b * x) ≠ 0 := by
    filter_upwards [h2, h4] with x h h'
    rw [hs]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h) h'
  refine ⟨⟨h1, hn, hn.mono fun x h => Or.inr ⟨one_div_ne_zero h, k, rfl⟩⟩,
    fun Φ i => ⟨Or.inl two_pos, (i.const_mul _).congr_deriv ?_⟩⟩
  have s0 : Real.sin (a + b * t) ≠ 0 := h2.self_of_nhds
  have c0 : Real.cos (a + b * t) ≠ 0 := h4.self_of_nhds
  change _ * (_ * PowerExt.real.pow (1 / Real.sin (2 * a + 2 * b * t)) (k : ℝ)) =
    _ * PowerExt.real.pow (1 / Real.sin (a + b * t)) (k : ℝ) *
      PowerExt.real.pow (1 / Real.cos (a + b * t)) (k : ℝ)
  have he : (1 / Real.sin (a + b * t)) ^ k * (1 / Real.cos (a + b * t)) ^ k =
      2 ^ k * (1 / Real.sin (2 * a + 2 * b * t)) ^ k := by
    rw [← mul_zpow, ← mul_zpow, hs]
    congr 1
    field_simp
  rw [hz, hz, hz, hz]
  linear_combination (-PowerExt.real.pow (c + d * t) m) * he

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.7.6 #1: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi476r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body rule1_nondegenerate.result
      rule1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * t)) (n + 1) = P.pow (I.sin (a + b * t)) n * (I.sin (a + b * t))
    ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.sin (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (I.sin (a + b * t)) n = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule1_nondegenerate_fractional_real : rule1_nondegenerate.HoldsF .real :=
  rubi476r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule1_nondegenerate_fractional_complex : rule1_nondegenerate.HoldsF .complex :=
  rubi476r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #2: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi476r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body rule2_nondegenerate.result
      rule2_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * t)) (n + 1) = P.pow (I.cos (a + b * t)) n * (I.cos (a + b * t))
    ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.cos (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (I.cos (a + b * t)) n = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi476r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi476r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #16: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi476r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule19_nondegenerate.conditions
      rule19_nondegenerate.body rule19_nondegenerate.result
      rule19_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule19_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (c + d * t)) (n + 1) = P.pow (a + b * I.sin (c + d * t)) n *
    (a + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.sin (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule19_nondegenerate_fractional_real : rule19_nondegenerate.HoldsF .real :=
  rubi476r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule19_nondegenerate_fractional_complex : rule19_nondegenerate.HoldsF .complex :=
  rubi476r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #17: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi476r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions
      rule20_nondegenerate.body rule20_nondegenerate.result
      rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (c + d * t)) (n + 1) = P.pow (a + b * I.cos (c + d * t)) n *
    (a + b * I.cos (c + d * t)) ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.cos (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * cs1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  rubi476r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex :=
  rubi476r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.7.6 #10: splitting into two integrals. -/
theorem rubi476r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule10.conditions
      rule10.body rule10.result
      rule10.integrals := by
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.tan (a + b * t)) (p + (-2)) = P.pow (I.tan (a + b * t)) p /
    (I.tan (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) p = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rule10_fractional_real : rule10.HoldsF .real :=
  rubi476r10_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  rubi476r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.7.6 #11: splitting into two integrals. -/
theorem rubi476r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule11.conditions
      rule11.body rule11.result
      rule11.integrals := by
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tan_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sec (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sec (a + b * t)) (n + 2) = P.pow (I.fn Op1.sec (a + b * t)) n *
    (I.fn Op1.sec (a + b * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.tan (a + b * t)) (p + (-2)) = P.pow (I.tan (a + b * t)) p /
    (I.tan (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) n = W4 at *
  generalize P.pow (c + d * t) m = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rule11_fractional_real : rule11.HoldsF .real :=
  rubi476r11_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule11_fractional_complex : rule11.HoldsF .complex :=
  rubi476r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.7.6 #12: splitting into two integrals. -/
theorem rubi476r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body rule12.result
      rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cot (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cot (a + b * t)) (p + (-2)) = P.pow (I.fn Op1.cot (a + b * t)) p /
    (I.fn Op1.cot (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) p = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rule12_fractional_real : rule12.HoldsF .real :=
  rubi476r12_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  rubi476r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.7.6 #13: splitting into two integrals. -/
theorem rubi476r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result
      rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.cot_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cot (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csc (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cot (a + b * t)) (p + (-2)) = P.pow (I.fn Op1.cot (a + b * t)) p /
    (I.fn Op1.cot (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn Op1.csc (a + b * t)) (n + 2) = P.pow (I.fn Op1.csc (a + b * t)) n *
    (I.fn Op1.csc (a + b * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) n = W4 at *
  generalize P.pow (c + d * t) m = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rule13_fractional_real : rule13.HoldsF .real :=
  rubi476r13_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  rubi476r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #19: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi476r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule22_nondegenerate.conditions
      rule22_nondegenerate.body rule22_nondegenerate.result
      rule22_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule22_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.cot (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.cot (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (Toolkit.hasDerivAt_interp_cot fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.cot (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.cot (c + d * t)) n * (a + b * I.fn Op1.cot (c + d * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (cs1 * sn1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF .real :=
  rubi476r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule22_nondegenerate_fractional_complex : rule22_nondegenerate.HoldsF .complex :=
  rubi476r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #21: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi476r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions
      rule24_nondegenerate.body rule24_nondegenerate.result
      rule24_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule24_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := fc.csc_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (Toolkit.hasDerivAt_interp_csc fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.csc (c + d * t)) n * (a + b * I.fn Op1.csc (c + d * t)) ^ 1 :=
    K.pow_shift hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sn1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real :=
  rubi476r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF .complex :=
  rubi476r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #9: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi476r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cot (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cot (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.hasDerivAt_interp_cot fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cot (a + b * t)) (n + 1) = P.pow (I.fn Op1.cot (a + b * t)) n *
    (I.fn Op1.cot (a + b * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  rubi476r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  rubi476r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #18: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi476r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule21_nondegenerate.conditions
      rule21_nondegenerate.body rule21_nondegenerate.result
      rule21_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule21_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.tan (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.tan (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (Toolkit.hasDerivAt_interp_tan fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.tan (c + d * t)) (n + 1) = P.pow (a + b * I.tan (c + d * t)) n *
    (a + b * I.tan (c + d * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (a + b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (sn1 * cs1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rule21_nondegenerate_fractional_real : rule21_nondegenerate.HoldsF .real :=
  rubi476r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule21_nondegenerate_fractional_complex : rule21_nondegenerate.HoldsF .complex :=
  rubi476r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #20: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi476r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions
      rule23_nondegenerate.body rule23_nondegenerate.result
      rule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule23_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := fc.sec_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.sec (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.sec (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (Toolkit.hasDerivAt_interp_sec fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.sec (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.sec (c + d * t)) n * (a + b * I.fn Op1.sec (c + d * t)) ^ 1 :=
    K.pow_shift hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (a + b * (I.cos (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.cos (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * cs1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
  rubi476r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
  rubi476r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #8: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi476r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body rule8_nondegenerate.result
      rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.tan (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.hasDerivAt_interp_tan fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.tan (a + b * t)) (n + 1) = P.pow (I.tan (a + b * t)) n * (I.tan (a + b * t))
    ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rubi476r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  rubi476r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #6: lowering `m` by 1. -/
theorem rubi476r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body rule6_nondegenerate.result
      rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tan_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sec (a + b * v)) hb3.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.hasDerivAt_interp_sec fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi476r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi476r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #7: lowering `m` by 1. -/
theorem rubi476r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body rule7_nondegenerate.result
      rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.cot_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csc (a + b * v)) hb3.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.hasDerivAt_interp_csc fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi476r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi476r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Integration by parts for `L ^ m * S ^ n * g`, where `g` is a multiple of the derivative of
`S`: rules 6 to 9 and 21 to 24 for integer exponents.  `K` is the constant factor of the result. -/
private theorem zpow_parts {L S Φ : 𝕜 → 𝕜} {l s g K t : 𝕜} {m n : ℤ} (hL : HasDerivAt L l t)
    (hS : HasDerivAt S s t) (hm : 0 < m) (h0 : S t ≠ 0 ∨ 0 ≤ n) (hK : (n + 1) * s * K = g)
    (hΦ : HasDerivAt Φ (L t ^ (m + -1) * S t ^ (n + 1)) t) :
    HasDerivAt (fun x => L x ^ m * S x ^ (n + 1) * K + -(l * m * K * Φ x))
      (L t ^ m * S t ^ n * g) t := by
  have h1 := (hasDerivAt_zpow m (L t) (.inr hm.le)).comp t hL
  have h2 := (hasDerivAt_zpow (n + 1) (S t) (h0.imp_right (by omega))).comp t hS
  refine (((h1.mul h2).mul_const K).add (hΦ.const_mul _).neg).congr_deriv ?_
  simp only [Function.comp_apply, add_sub_cancel_right, Int.cast_add, Int.cast_one,
    ← sub_eq_add_neg, ← hK]
  ring

/-- The derivative of `u + v x`. -/
private theorem hasDerivAt_affine (u v t : 𝕜) : HasDerivAt (fun x => u + v * x) v t := by
  simpa using ((hasDerivAt_id' t).const_mul v).const_add u

/-- The condition `m > 0`, read in the integers. -/
private theorem int_pos_of_lt {I : Interp 𝕜} (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {v : 𝕜}
    {m : ℤ} (hv : v = m) (h : I.lt 0 v) : 0 < m := by
  exact_mod_cast (hlt 0 m).1 (by simpa [hv] using h)

/-- 4.7.6 #6 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rule6_nondegenerate_holds (I : Interp 𝕜) (fc : FunCalc I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
      rule6_nondegenerate.result rule6_nondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rule6_nondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rule6_nondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have hp : env "p" = 1 := by
    simpa [rule6_nondegenerate, Cond.Holds, Defined, eval] using hcs (.eq (.var "p") (.int 1))
      (by simp [rule6_nondegenerate])
  simp [rule6_nondegenerate, Cond.Holds, Defined, eval, recEnv, hm, hn, hp,
    Toolkit.readPrev hm] at hcs hF ⊢
  obtain ⟨hm0, hb, hn0⟩ := hcs
  have hm0 := int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hF
  have hcos := fc.sec_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, h3⟩, fun Φ hΦ => ⟨⟨⟨h1, h2, h3⟩, hb, hn0⟩, ?_⟩⟩
  have hS := (Toolkit.hasDerivAt_interp_sec fc hcos).comp t (hasDerivAt_affine (env "a") (env "b") t)
  have hs : I.fn .sec (env "a" + env "b" * t) ≠ 0 := by
    rw [fc.sec_eq]; exact inv_ne_zero hcos
  rw [em]
  rw [en] at hn0 ⊢
  have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (m + -1) *
      I.fn .sec (env "a" + env "b" * t) ^ (n - 1 + 1)) t := by simpa using hΦ
  have key := zpow_parts (n := n - 1) (K := ((n : 𝕜)⁻¹ * (env "b")⁻¹))
    (hasDerivAt_affine (env "c") (env "d") t) hS hm0 (.inl hs) rfl hΦ'
  simp only [sub_add_cancel, Function.comp_apply] at key
  refine (key.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · rw [zpow_sub_one₀ hs]
    simp only [fc.tan_eq, fc.sec_eq]
    push_cast
    field_simp
    ring
  · ring

theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real :=
  rule6_nondegenerate_holds Interp.real FunCalc.real Interp.real_lt_rat

/-- 4.7.6 #7 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rule7_nondegenerate_holds (I : Interp 𝕜) (fc : FunCalc I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
      rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rule7_nondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rule7_nondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have hp : env "p" = 1 := by
    simpa [rule7_nondegenerate, Cond.Holds, Defined, eval] using hcs (.eq (.var "p") (.int 1))
      (by simp [rule7_nondegenerate])
  simp [rule7_nondegenerate, Cond.Holds, Defined, eval, recEnv, hm, hn, hp,
    Toolkit.readPrev hm] at hcs hF ⊢
  obtain ⟨hm0, hb, hn0⟩ := hcs
  have hm0 := int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hF
  have hsin := fc.csc_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, h3⟩, fun Φ hΦ => ⟨⟨⟨h1, h2, h3⟩, hb, hn0⟩, ?_⟩⟩
  have hS := (Toolkit.hasDerivAt_interp_csc fc hsin).comp t (hasDerivAt_affine (env "a") (env "b") t)
  have hs : I.fn .csc (env "a" + env "b" * t) ≠ 0 := by
    rw [fc.csc_eq]; exact inv_ne_zero hsin
  rw [em]
  rw [en] at hn0 ⊢
  have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (m + -1) *
      I.fn .csc (env "a" + env "b" * t) ^ (n - 1 + 1)) t := by simpa using hΦ
  have key := zpow_parts (n := n - 1) (K := (-((n : 𝕜)⁻¹ * (env "b")⁻¹)))
    (hasDerivAt_affine (env "c") (env "d") t) hS hm0 (.inl hs) rfl hΦ'
  simp only [sub_add_cancel, Function.comp_apply] at key
  refine (key.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · rw [zpow_sub_one₀ hs]
    simp only [fc.cot_eq, fc.csc_eq]
    push_cast
    field_simp
    ring
  · ring

theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real :=
  rule7_nondegenerate_holds Interp.real FunCalc.real Interp.real_lt_rat

/-- 4.7.6 #8 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rule8_nondegenerate_holds (I : Interp 𝕜) (fc : FunCalc I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule8_nondegenerate.conditions rule8_nondegenerate.body
      rule8_nondegenerate.result rule8_nondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rule8_nondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rule8_nondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rule8_nondegenerate, Cond.Holds, Defined, eval, recEnv, hm, hn,
    Toolkit.readPrev hm,
    Toolkit.affineTransfer_readNext hn] at hcs hF ⊢
  obtain ⟨hm0, -, hb, hn1⟩ := hcs
  have hm0 := int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h4⟩, h2, h3⟩ := hF
  have hcos := fc.tan_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, hb, hn1⟩, ?_⟩⟩
  have hS := (Toolkit.hasDerivAt_interp_tan fc hcos).comp t (hasDerivAt_affine (env "a") (env "b") t)
  have h0 : I.tan (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((zpow_parts (K := (((n : 𝕜) + 1)⁻¹ * (env "b")⁻¹))
    (hasDerivAt_affine (env "c") (env "d") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.sec_eq]
    field_simp
  · simp only [Function.comp_apply]

theorem rule8_nondegenerate_real : rule8_nondegenerate.Holds .real :=
  rule8_nondegenerate_holds Interp.real FunCalc.real Interp.real_lt_rat

theorem rule8_nondegenerate_complex : rule8_nondegenerate.Holds .complex :=
  rule8_nondegenerate_holds Interp.complex FunCalc.complex Interp.complex_lt_rat

/-- 4.7.6 #9 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rule9_nondegenerate_holds (I : Interp 𝕜) (fc : FunCalc I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
      rule9_nondegenerate.result rule9_nondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rule9_nondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rule9_nondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rule9_nondegenerate, Cond.Holds, Defined, eval, recEnv, hm, hn,
    Toolkit.readPrev hm,
    Toolkit.affineTransfer_readNext hn] at hcs hF ⊢
  obtain ⟨hm0, -, hb, hn1⟩ := hcs
  have hm0 := int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h4⟩, h2, h3⟩ := hF
  have hsin := fc.cot_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, hb, hn1⟩, ?_⟩⟩
  have hS := (Toolkit.hasDerivAt_interp_cot fc hsin).comp t (hasDerivAt_affine (env "a") (env "b") t)
  have h0 : I.fn .cot (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((zpow_parts (K := (-(((n : 𝕜) + 1)⁻¹ * (env "b")⁻¹)))
    (hasDerivAt_affine (env "c") (env "d") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.csc_eq]
    field_simp
  · simp only [Function.comp_apply]
    ring

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real :=
  rule9_nondegenerate_holds Interp.real FunCalc.real Interp.real_lt_rat

theorem rule9_nondegenerate_complex : rule9_nondegenerate.Holds .complex :=
  rule9_nondegenerate_holds Interp.complex FunCalc.complex Interp.complex_lt_rat

/-- 4.7.6 #18 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rule21_nondegenerate_holds (I : Interp 𝕜) (fc : FunCalc I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule21_nondegenerate.conditions rule21_nondegenerate.body
      rule21_nondegenerate.result rule21_nondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rule21_nondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rule21_nondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rule21_nondegenerate, Cond.Holds, Defined, eval, recEnv, hm, hn,
    Toolkit.readPrev hm,
    Toolkit.affineTransfer_readNext hn] at hcs hF ⊢
  obtain ⟨hm0, -, ⟨hb, hd⟩, hn1⟩ := hcs
  have hm0 := int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h4⟩, h2, h3⟩ := hF
  have hcos := fc.tan_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, ⟨hb, hd⟩, hn1⟩, ?_⟩⟩
  have hS := ((Toolkit.hasDerivAt_interp_tan fc hcos).comp t (hasDerivAt_affine (env "c") (env "d") t)).const_mul
    (env "b") |>.const_add (env "a")
  have h0 : env "a" + env "b" * I.tan (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((zpow_parts (K := (((n : 𝕜) + 1)⁻¹ * ((env "d")⁻¹ * (env "b")⁻¹)))
    (hasDerivAt_affine (env "e") (env "f") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.sec_eq]
    field_simp
  · simp only [Function.comp_apply]

theorem rule21_nondegenerate_real : rule21_nondegenerate.Holds .real :=
  rule21_nondegenerate_holds Interp.real FunCalc.real Interp.real_lt_rat

theorem rule21_nondegenerate_complex : rule21_nondegenerate.Holds .complex :=
  rule21_nondegenerate_holds Interp.complex FunCalc.complex Interp.complex_lt_rat

/-- 4.7.6 #19 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rule22_nondegenerate_holds (I : Interp 𝕜) (fc : FunCalc I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule22_nondegenerate.conditions rule22_nondegenerate.body
      rule22_nondegenerate.result rule22_nondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rule22_nondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rule22_nondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rule22_nondegenerate, Cond.Holds, Defined, eval, recEnv, hm, hn,
    Toolkit.readPrev hm,
    Toolkit.affineTransfer_readNext hn] at hcs hF ⊢
  obtain ⟨hm0, -, ⟨hb, hd⟩, hn1⟩ := hcs
  have hm0 := int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h4⟩, h2, h3⟩ := hF
  have hsin := fc.cot_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, ⟨hb, hd⟩, hn1⟩, ?_⟩⟩
  have hS := ((Toolkit.hasDerivAt_interp_cot fc hsin).comp t (hasDerivAt_affine (env "c") (env "d") t)).const_mul
    (env "b") |>.const_add (env "a")
  have h0 : env "a" + env "b" * I.fn .cot (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((zpow_parts (K := (-(((n : 𝕜) + 1)⁻¹ * ((env "d")⁻¹ * (env "b")⁻¹))))
    (hasDerivAt_affine (env "e") (env "f") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.csc_eq]
    field_simp
  · simp only [Function.comp_apply]
    ring

theorem rule22_nondegenerate_real : rule22_nondegenerate.Holds .real :=
  rule22_nondegenerate_holds Interp.real FunCalc.real Interp.real_lt_rat

theorem rule22_nondegenerate_complex : rule22_nondegenerate.Holds .complex :=
  rule22_nondegenerate_holds Interp.complex FunCalc.complex Interp.complex_lt_rat

/-- 4.7.6 #20 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rule23_nondegenerate_holds (I : Interp 𝕜) (fc : FunCalc I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
      rule23_nondegenerate.result rule23_nondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rule23_nondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rule23_nondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rule23_nondegenerate, Cond.Holds, Defined, eval, recEnv, hm, hn,
    Toolkit.readPrev hm,
    Toolkit.affineTransfer_readNext hn] at hcs hF ⊢
  obtain ⟨hm0, -, ⟨hb, hd⟩, hn1⟩ := hcs
  have hm0 := int_pos_of_lt hlt em hm0
  obtain ⟨⟨⟨h1, h4⟩, h5⟩, h2, h3⟩ := hF
  have hcos := fc.sec_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, ⟨hb, hd⟩, hn1⟩, ?_⟩⟩
  have hS := ((Toolkit.hasDerivAt_interp_sec fc hcos).comp t (hasDerivAt_affine (env "c") (env "d") t)).const_mul
    (env "b") |>.const_add (env "a")
  have h0 : env "a" + env "b" * I.fn .sec (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((zpow_parts (K := (((n : 𝕜) + 1)⁻¹ * ((env "d")⁻¹ * (env "b")⁻¹)))
    (hasDerivAt_affine (env "e") (env "f") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.sec_eq, fc.tan_eq]
    field_simp
  · simp only [Function.comp_apply]

theorem rule23_nondegenerate_real : rule23_nondegenerate.Holds .real :=
  rule23_nondegenerate_holds Interp.real FunCalc.real Interp.real_lt_rat

theorem rule23_nondegenerate_complex : rule23_nondegenerate.Holds .complex :=
  rule23_nondegenerate_holds Interp.complex FunCalc.complex Interp.complex_lt_rat

/-- 4.7.6 #21 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rule24_nondegenerate_holds (I : Interp 𝕜) (fc : FunCalc I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule24_nondegenerate.conditions rule24_nondegenerate.body
      rule24_nondegenerate.result rule24_nondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rule24_nondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rule24_nondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rule24_nondegenerate, Cond.Holds, Defined, eval, recEnv, hm, hn,
    Toolkit.readPrev hm,
    Toolkit.affineTransfer_readNext hn] at hcs hF ⊢
  obtain ⟨hm0, -, ⟨hb, hd⟩, hn1⟩ := hcs
  have hm0 := int_pos_of_lt hlt em hm0
  obtain ⟨⟨⟨h1, h4⟩, h5⟩, h2, h3⟩ := hF
  have hsin := fc.csc_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, ⟨hb, hd⟩, hn1⟩, ?_⟩⟩
  have hS := ((Toolkit.hasDerivAt_interp_csc fc hsin).comp t (hasDerivAt_affine (env "c") (env "d") t)).const_mul
    (env "b") |>.const_add (env "a")
  have h0 : env "a" + env "b" * I.fn .csc (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((zpow_parts (K := (-(((n : 𝕜) + 1)⁻¹ * ((env "d")⁻¹ * (env "b")⁻¹))))
    (hasDerivAt_affine (env "e") (env "f") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.csc_eq, fc.cot_eq]
    field_simp
  · simp only [Function.comp_apply]
    ring

theorem rule24_nondegenerate_real : rule24_nondegenerate.Holds .real :=
  rule24_nondegenerate_holds Interp.real FunCalc.real Interp.real_lt_rat

theorem rule24_nondegenerate_complex : rule24_nondegenerate.Holds .complex :=
  rule24_nondegenerate_holds Interp.complex FunCalc.complex Interp.complex_lt_rat

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp3 := L.shift (v := I.tan (a + b * x)) (e := p + -1 * 2) (r := P.pow (I.tan (a + b * x)) p * (I.tan (a + b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.sin (a + b * x)) (e := n + -1 * 2) (r := P.pow (I.sin (a + b * x)) n * (I.sin (a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H4, H5⟩, H6, hp3.1⟩, ⟨H4, hp4.1⟩, H6, H7⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (c + d * x) m * P.pow (I.sin (a + b * x)) n * P.pow (I.tan (a + b * x)) p * (I.sin (a + b * x) - 1) * (I.sin (a + b * x) + 1) * (I.cos (a + b * x) * I.tan (a + b * x) + I.sin (a + b * x)))) / (I.cos (a + b * x) * I.sin (a + b * x) ^ 2 * I.tan (a + b * x) ^ 2)) (L.fn.tan_eq (a + b * x)) ?_
  refine eq_of_relation ((-(P.pow (c + d * x) m * P.pow (I.sin (a + b * x)) n * P.pow (I.tan (a + b * x)) p)) / (I.cos (a + b * x) ^ 2 * I.tan (a + b * x) ^ 2)) (L.fn.cos_sq_eq (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : I.tan (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.tan (a + b * x) = X2 at *
  generalize P.pow (c + d * x) m = X3 at *
  generalize P.pow X1 n = X4 at *
  generalize P.pow X2 p = X5 at *
  field_simp
  ring

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_reduction Laws.real

theorem rule4_fractional_complex : rule4.HoldsF .complex := rule4_reduction Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.reduction (derivative% rule5) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp3 := L.shift (v := I.fn .cot (a + b * x)) (e := p + -1 * 2) (r := P.pow (I.fn .cot (a + b * x)) p * (I.fn .cot (a + b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.cos (a + b * x)) (e := n + -1 * 2) (r := P.pow (I.cos (a + b * x)) n * (I.cos (a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H4, H5⟩, H6, hp3.1⟩, ⟨H4, hp4.1⟩, H6, H7⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (c + d * x) m * P.pow (I.cos (a + b * x)) n * P.pow (I.fn .cot (a + b * x)) p * (I.cos (a + b * x) - 1) * (I.cos (a + b * x) + 1) * (I.cos (a + b * x) + I.fn .cot (a + b * x) * I.sin (a + b * x)))) / (I.sin (a + b * x) * I.cos (a + b * x) ^ 2 * I.fn .cot (a + b * x) ^ 2)) (L.fn.cot_eq (a + b * x)) ?_
  refine eq_of_relation ((-(P.pow (c + d * x) m * P.pow (I.cos (a + b * x)) n * P.pow (I.fn .cot (a + b * x)) p)) / (I.fn .cot (a + b * x) ^ 2 * I.sin (a + b * x) ^ 2)) (L.fn.cos_sq_eq (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : I.fn .cot (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx3 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H6)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.fn .cot (a + b * x) = X2 at *
  generalize P.pow (c + d * x) m = X3 at *
  generalize P.pow X1 n = X4 at *
  generalize P.pow X2 p = X5 at *
  field_simp
  ring

theorem rule5_fractional_real : rule5.HoldsF .real := rule5_reduction Laws.real

theorem rule5_fractional_complex : rule5.HoldsF .complex := rule5_reduction Laws.complex

end

end OSR.Rubi.S4_7_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_7_6.rule1_listRule1_complex : OSR.Rubi.S4_7_6.rule1_listRule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_6.rule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule1_listRule1, OSR.Rubi.S4_7_6.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule1_nondegenerate_complex

theorem OSR.Rubi.S4_7_6.rule1_listRule1_fractional_complex : OSR.Rubi.S4_7_6.rule1_listRule1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule1_listRule1, OSR.Rubi.S4_7_6.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule1_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule1_listRule1_fractional_real : OSR.Rubi.S4_7_6.rule1_listRule1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule1_listRule1, OSR.Rubi.S4_7_6.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule1_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule1_listRule1_real : OSR.Rubi.S4_7_6.rule1_listRule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule1_listRule1, OSR.Rubi.S4_7_6.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule1_listRule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule1_nondegenerate_real

theorem OSR.Rubi.S4_7_6.rule19_listRule16_complex : OSR.Rubi.S4_7_6.rule19_listRule16.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_6.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule19_listRule16, OSR.Rubi.S4_7_6.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule19_nondegenerate_complex

theorem OSR.Rubi.S4_7_6.rule19_listRule16_fractional_complex : OSR.Rubi.S4_7_6.rule19_listRule16.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule19_listRule16, OSR.Rubi.S4_7_6.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule19_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule19_listRule16_fractional_real : OSR.Rubi.S4_7_6.rule19_listRule16.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule19_listRule16, OSR.Rubi.S4_7_6.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule19_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule19_listRule16_real : OSR.Rubi.S4_7_6.rule19_listRule16.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule19_listRule16, OSR.Rubi.S4_7_6.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule19_listRule16])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule19_nondegenerate_real

theorem OSR.Rubi.S4_7_6.rule20_complex : OSR.Rubi.S4_7_6.rule20.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_6.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule20, OSR.Rubi.S4_7_6.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule20_nondegenerate_complex

theorem OSR.Rubi.S4_7_6.rule20_fractional_complex : OSR.Rubi.S4_7_6.rule20.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule20, OSR.Rubi.S4_7_6.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule20_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule20_fractional_real : OSR.Rubi.S4_7_6.rule20.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule20, OSR.Rubi.S4_7_6.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule20_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule20_real : OSR.Rubi.S4_7_6.rule20.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule20, OSR.Rubi.S4_7_6.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule20])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule20_nondegenerate_real

theorem OSR.Rubi.S4_7_6.rule21_listRule18_complex : OSR.Rubi.S4_7_6.rule21_listRule18.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_6.rule21_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule21_listRule18, OSR.Rubi.S4_7_6.rule21_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule21_nondegenerate_complex

theorem OSR.Rubi.S4_7_6.rule21_listRule18_fractional_complex : OSR.Rubi.S4_7_6.rule21_listRule18.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule21_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule21_listRule18, OSR.Rubi.S4_7_6.rule21_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule21_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule21_listRule18_fractional_real : OSR.Rubi.S4_7_6.rule21_listRule18.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule21_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule21_listRule18, OSR.Rubi.S4_7_6.rule21_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule21_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule21_listRule18_real : OSR.Rubi.S4_7_6.rule21_listRule18.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule21_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule21_listRule18, OSR.Rubi.S4_7_6.rule21_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule21_listRule18])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule21_nondegenerate_real

theorem OSR.Rubi.S4_7_6.rule22_complex : OSR.Rubi.S4_7_6.rule22.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_6.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule22, OSR.Rubi.S4_7_6.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule22_nondegenerate_complex

theorem OSR.Rubi.S4_7_6.rule22_fractional_complex : OSR.Rubi.S4_7_6.rule22.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule22, OSR.Rubi.S4_7_6.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule22_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule22_fractional_real : OSR.Rubi.S4_7_6.rule22.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule22, OSR.Rubi.S4_7_6.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule22_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule22_real : OSR.Rubi.S4_7_6.rule22.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule22, OSR.Rubi.S4_7_6.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule22])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule22_nondegenerate_real

theorem OSR.Rubi.S4_7_6.rule2_complex : OSR.Rubi.S4_7_6.rule2.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_6.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule2, OSR.Rubi.S4_7_6.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule2])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule2])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule2_nondegenerate_complex

theorem OSR.Rubi.S4_7_6.rule2_fractional_complex : OSR.Rubi.S4_7_6.rule2.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule2, OSR.Rubi.S4_7_6.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule2])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule2])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule2])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule2_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule2_fractional_real : OSR.Rubi.S4_7_6.rule2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule2, OSR.Rubi.S4_7_6.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule2])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule2])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule2])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule2_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule2_real : OSR.Rubi.S4_7_6.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule2, OSR.Rubi.S4_7_6.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule2])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule2])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule2_nondegenerate_real

theorem OSR.Rubi.S4_7_6.rule23_listRule20_complex : OSR.Rubi.S4_7_6.rule23_listRule20.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_6.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule23_listRule20, OSR.Rubi.S4_7_6.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule23_nondegenerate_complex

theorem OSR.Rubi.S4_7_6.rule23_listRule20_fractional_complex : OSR.Rubi.S4_7_6.rule23_listRule20.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule23_listRule20, OSR.Rubi.S4_7_6.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule23_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule23_listRule20_fractional_real : OSR.Rubi.S4_7_6.rule23_listRule20.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule23_listRule20, OSR.Rubi.S4_7_6.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule23_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule23_listRule20_real : OSR.Rubi.S4_7_6.rule23_listRule20.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule23_listRule20, OSR.Rubi.S4_7_6.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule23_listRule20])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule23_nondegenerate_real

theorem OSR.Rubi.S4_7_6.rule24_complex : OSR.Rubi.S4_7_6.rule24.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_6.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule24, OSR.Rubi.S4_7_6.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule24_nondegenerate_complex

theorem OSR.Rubi.S4_7_6.rule24_fractional_complex : OSR.Rubi.S4_7_6.rule24.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule24, OSR.Rubi.S4_7_6.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule24_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule24_fractional_real : OSR.Rubi.S4_7_6.rule24.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule24, OSR.Rubi.S4_7_6.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule24_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule24_real : OSR.Rubi.S4_7_6.rule24.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule24, OSR.Rubi.S4_7_6.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule24])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule24_nondegenerate_real

theorem OSR.Rubi.S4_7_6.rule6_listRule6_fractional_complex : OSR.Rubi.S4_7_6.rule6_listRule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule6_listRule6, OSR.Rubi.S4_7_6.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule6_listRule6])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule6_listRule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule6_listRule6_fractional_real : OSR.Rubi.S4_7_6.rule6_listRule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule6_listRule6, OSR.Rubi.S4_7_6.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule6_listRule6])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule6_listRule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule6_listRule6_real : OSR.Rubi.S4_7_6.rule6_listRule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule6_listRule6, OSR.Rubi.S4_7_6.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule6_listRule6])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule6_listRule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule6_nondegenerate_real

theorem OSR.Rubi.S4_7_6.rule7_fractional_complex : OSR.Rubi.S4_7_6.rule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule7, OSR.Rubi.S4_7_6.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule7])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule7_fractional_real : OSR.Rubi.S4_7_6.rule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule7, OSR.Rubi.S4_7_6.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule7])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule7_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule7_real : OSR.Rubi.S4_7_6.rule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule7, OSR.Rubi.S4_7_6.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule7])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule7_nondegenerate_real

theorem OSR.Rubi.S4_7_6.rule8_listRule8_complex : OSR.Rubi.S4_7_6.rule8_listRule8.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_6.rule8_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule8_listRule8, OSR.Rubi.S4_7_6.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule8_nondegenerate_complex

theorem OSR.Rubi.S4_7_6.rule8_listRule8_fractional_complex : OSR.Rubi.S4_7_6.rule8_listRule8.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule8_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule8_listRule8, OSR.Rubi.S4_7_6.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule8_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule8_listRule8_fractional_real : OSR.Rubi.S4_7_6.rule8_listRule8.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule8_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule8_listRule8, OSR.Rubi.S4_7_6.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule8_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule8_listRule8_real : OSR.Rubi.S4_7_6.rule8_listRule8.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule8_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule8_listRule8, OSR.Rubi.S4_7_6.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule8_listRule8])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule8_nondegenerate_real

theorem OSR.Rubi.S4_7_6.rule9_complex : OSR.Rubi.S4_7_6.rule9.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_6.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule9, OSR.Rubi.S4_7_6.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule9])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule9])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule9_nondegenerate_complex

theorem OSR.Rubi.S4_7_6.rule9_fractional_complex : OSR.Rubi.S4_7_6.rule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_6.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule9, OSR.Rubi.S4_7_6.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule9])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule9])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_6.rule9_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_6.rule9_fractional_real : OSR.Rubi.S4_7_6.rule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_6.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule9, OSR.Rubi.S4_7_6.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule9])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule9])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule9_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_6.rule9_real : OSR.Rubi.S4_7_6.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_6.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_7_6.rule9, OSR.Rubi.S4_7_6.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S4_7_6.rule9])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule9])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_6.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_6.rule9_nondegenerate_real
