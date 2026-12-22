module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_5_2_1.Stated
public import OSR.Rubi.C4.S4_5_4_1.Stated
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! Lemmas shared by the proofs of the secant sections. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400

theorem sqrt_cot_ne : √(Real.pi/6 * (Real.cos 1 / Real.sin 1)) ≠ 0 :=
  (Real.sqrt_pos.mpr (mul_pos (by positivity) (div_pos real_cos_one_pos real_sin_one_pos))).ne'

end

section
open OSR OSR.Calculus Filter Topology

def lp53RefR6_r45 : CRule where
  id := "integration.release4173_4_5_2_2_r17"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "c") (.var "g")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 4544
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def lp53RefR6_r82 : CRule where
  id := "integration.release4173_4_5_10_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .arctanh (.app1 .exp (.app2 .mul (.var "ImaginaryI") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "f") (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .ln (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.var "ImaginaryI") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .ln (.app2 .add (.int (1)) (.app1 .exp (.app2 .mul (.var "ImaginaryI") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0))]
  independent := ["ImaginaryI", "c", "d", "e", "f", "m"]
  priority := 4761
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r238 : CRule where
  id := "integration.release4173_4_5_1_2_r68"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:68"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.var "n") (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "n") (.int (1)))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ge (.int (-1)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "d", "e", "f", "n"]
  priority := 4430
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#68", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r240 : CRule where
  id := "integration.release4173_4_5_1_2_r72"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:72"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "n")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.app2 .add (.var "n") (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.int (3)))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ge (.int (-1)) (.var "n"), .int (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "d", "e", "f", "n"]
  priority := 4434
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#72", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r241 : CRule where
  id := "integration.release4173_4_5_1_2_r76"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:76"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.pow (.app2 .mul (.var "a") (.var "f")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.int (2)) (.var "a")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int (1)) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "e", "f"]
  priority := 4438
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#76", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r252 : CRule where
  id := "integration.release4173_4_5_2_2_r17"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "c") (.var "g")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  priority := 4544
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r253 : CRule where
  id := "integration.release4173_4_5_2_2_r20"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m:20"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 4547
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#20", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r265 : CRule where
  id := "integration.release4173_4_5_3_1_r27"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:27"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (0)) (.var "n")]
  independent := ["A", "B", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4600
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#27", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r267 : CRule where
  id := "integration.release4173_4_5_3_1_r34"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int (2)))) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "m") (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "b")) (.var "d")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "B")) (.app2 .add (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.int (1)))))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "n") (.int (1))]
  independent := ["A", "B", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4607
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem cancel_cotangent_quotient {𝕜 : Type} [Field 𝕜] (a b u v : 𝕜) (hu : u ≠ 0)
    (h : v / u ≠ 0) : v ≠ 0 ∧ (a + b * u⁻¹)*(v/u)⁻¹ = (b+a*u)*v⁻¹ := by
  have hv := (div_ne_zero_iff.mp h).1
  exact ⟨hv, by field_simp; ring⟩

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem sourceCosecant_split (a b S : ℝ) (hs : S ≠ 0) : a+b*S⁻¹ = (b+a*S)/S := by field_simp; ring

end

end OSR.Toolkit

namespace OSR.Lp46Elementary

section
open OSR OSR.Calculus Filter Topology

theorem cotSlope {u : ℝ → ℝ} {t f : ℝ} (hu : HasDerivAt u f t)
    (hs : Real.sin (u t) ≠ 0) : HasDerivAt (fun z => Real.cot (u z))
      (-f / (Real.sin (u t))^2) t := by
  simp only [Real.cot_eq_cos_div_sin]
  apply (hu.cos.div hu.sin hs).congr_deriv
  field_simp [hs]
  linear_combination -f * Real.sin_sq_add_cos_sq (u t)

end

end OSR.Lp46Elementary

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

noncomputable def lp37TrigChart_phase (env : String → ℝ) (w : ℝ) := env "e" + env "f"*w

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

/-- A zero of the radicand on the interior would have zero derivative.
For a moving phase this would force the excluded equality a² = b². -/
theorem csc_radicand_pos {a b e f t : ℝ}
    (hab : a^2 + -b^2 ≠ 0) (hg : f ≠ 0 ∨ a+b*Fn.csc e ≠ 0)
    (hs : Real.sin (e+f*t) ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ a+b*Fn.csc (e+f*x)) :
    0 < a+b*Fn.csc (e+f*t) := by
  apply lt_of_le_of_ne h.self_of_nhds
  intro hz
  by_cases hf : f = 0
  · obtain he := hg.resolve_left (not_not.mpr hf)
    subst f
    exact he (by simpa using hz.symm)
  · have hp := ((hasDerivAt_id t).const_mul f).const_add e
    have hd := (((hp.sin).inv hs).const_mul b).const_add a
    have hmin : IsLocalMin (fun x => a+b*(Real.sin (e+f*x))⁻¹) t := by
      change ∀ᶠ x in 𝓝 t, a+b*(Real.sin (e+f*t))⁻¹ ≤ a+b*(Real.sin (e+f*x))⁻¹
      have ht : a+b*(Real.sin (e+f*t))⁻¹ = 0 := by simpa [Fn.csc, one_div] using hz.symm
      simpa only [ht, Fn.csc, one_div] using h
    have hd0 := hmin.hasDerivAt_eq_zero hd
    have hzero : a*Real.sin (e+f*t)+b=0 := by
      simp [Fn.csc, one_div] at hz
      field_simp [hs] at hz
      linarith
    have circ := Real.sin_sq_add_cos_sq (e+f*t)
    field_simp [hs] at hd0
    simp only [id_eq] at hd0
    apply hab
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_2_1_r24 with non-degeneracy conditions (numerically checked) -/
def rubi4521r24Nondeg : CRule where
  id := "integration.rubi_4_5_2_1_r24_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.var "e")))) (.int 0))]
  priority := 13717
  description := "RUBI 4.5.2.1 #24"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:24" "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#24"

/-- integration.rubi_4_5_2_2_r20 with non-degeneracy conditions (numerically checked) -/
def rubi4522r20Nondeg : CRule where
  id := "integration.rubi_4_5_2_2_r20_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.var "e")))) (.int 0))]
  priority := 13720
  description := "RUBI 4.5.2.2 #20"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:20" "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#20"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.3.1 #36 -/
def rubi4531r36 : CRule where
  id := "integration.rubi_4_5_3_1_r36"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "m") (.var "n")))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n")))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .gt (.var "n") (.int 0)]
  priority := 205253
  description := "RUBI 4.5.3.1 #36"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):36" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#36"

/-- RUBI 4.5.3.1 #37 -/
def rubi4531r37 : CRule where
  id := "integration.rubi_4_5_3_1_r37"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .ge (.int (-1)) (.var "n")]
  priority := 205254
  description := "RUBI 4.5.3.1 #37"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):37" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#37"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem r4521c21_a_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_5_2_1.rule21.conditions ++ extra) Rubi.S4_5_2_1.rule21.body Rubi.S4_5_2_1.rule21.result Rubi.S4_5_2_1.rule21.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_5_2_1.rule21.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_5_2_1.rule21.body) : env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_5_2_1.rule21.body Rubi.S4_5_2_1.rule21.result Rubi.S4_5_2_1.rule21.integrals[0]!.2 _ valid env gs t hs
  norm_num [Rubi.S4_5_2_1.rule21,Defined,eval,Interp.real,recEnv] at h
  tauto

theorem r4541c20_a_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_5_4_1.rule20.conditions ++ extra) Rubi.S4_5_4_1.rule20.body Rubi.S4_5_4_1.rule20.result Rubi.S4_5_4_1.rule20.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_5_4_1.rule20.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_5_4_1.rule20.body) : env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_5_4_1.rule20.body Rubi.S4_5_4_1.rule20.result Rubi.S4_5_4_1.rule20.integrals[0]!.2 _ valid env gs t hs
  norm_num [Rubi.S4_5_4_1.rule20,Defined,eval,Interp.real,recEnv] at h
  tauto

theorem r4541c21_a_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_5_4_1.rule21.conditions ++ extra) Rubi.S4_5_4_1.rule21.body Rubi.S4_5_4_1.rule21.result Rubi.S4_5_4_1.rule21.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_5_4_1.rule21.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_5_4_1.rule21.body) : env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := residual_defined_of_holds Rubi.S4_5_4_1.rule21.body Rubi.S4_5_4_1.rule21.result Rubi.S4_5_4_1.rule21.integrals[0]!.2 _ valid env gs t hs
  norm_num [Rubi.S4_5_4_1.rule21,Defined,eval,Interp.real,recEnv] at h
  tauto

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- The residual has a literal 3/2 exponent for every environment. -/
theorem r4512c67_residual_undefined (env:String → ℝ) (t:ℝ) :
    ¬ Defined Interp.real (Function.update env "x" t) Rubi.S4_5_1_2.rule67.integrals[0]!.2 := by
  norm_num [Rubi.S4_5_1_2.rule67,Defined,eval,Interp.real,intValue_real_three_halves_eq_none,div_eq_mul_inv]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_cot_defined_of_csc_defined (z : ℝ) (h : OSR.Interp.real.fnDefined .csc z) : OSR.Interp.real.fnDefined .cot z
  :=
  h

theorem complex_cot_defined_of_csc_defined (z : ℂ) (h : OSR.Interp.complex.fnDefined .csc z) :
  OSR.Interp.complex.fnDefined .cot z :=
  h

end

section
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.1.2 #80 -/
def rubi4512r80 : CRule where
  id := "integration.rubi_4_5_1_2_r80"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:80"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n")))]
  priority := 18605
  description := "RUBI 4.5.1.2 #80"
  provenance := Statements.Helpers.integrationRec193_migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:80" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#80"

/-- RUBI 4.5.1.2 #81 -/
def rubi4512r81 : CRule where
  id := "integration.rubi_4_5_1_2_r81"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int (-1)),
    .gt (.var "n") (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))]
  priority := 18636
  description := "RUBI 4.5.1.2 #81"
  provenance := Statements.Helpers.integrationRec193_migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:81" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#81"

end

section
open Calculus

/-- RUBI 4.5.2.1, Statements.Helpers.integrationRecovered_source rule 29 (OSR legacy ID). -/
def rubi_4_5_2_1_r29 : CRule where
  id := "integration.source_4_5_2_1_r29"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:29"
  x := "x"
  shape := .antiderivRec
  body := (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_root
    (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "d") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2)))
  result := (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x"))))))
    (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "d") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2))) (Statements.Helpers.integrationRecovered_pow
    (.app1 .cot (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))) (Statements.Helpers.integrationRecovered_z (-1)))) (Statements.Helpers.integrationRecovered_v "osrIntegral1"))
  integrals := [("osrIntegral1", (.app1 .cot (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [(.ne (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_v "c")) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1)) (Statements.Helpers.integrationRecovered_v "a")) (Statements.Helpers.integrationRecovered_v "d"))) (Statements.Helpers.integrationRecovered_z 0)), (.eq (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_pow
    (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1)) (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_z 2)))) (Statements.Helpers.integrationRecovered_z 0)), (.eq (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1))
    (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "d") (Statements.Helpers.integrationRecovered_z 2)))) (Statements.Helpers.integrationRecovered_z 0))]
  priority := 104400
  description := "RUBI 4.5.2.1, source rule 29 (OSR legacy ID)"
  provenance := Statements.Helpers.integrationRecovered_source "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:29"
    "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#29" "4.16.1"

/-- RUBI 4.5.2.1, Statements.Helpers.integrationRecovered_source rule 39 (OSR legacy ID). -/
def rubi_4_5_2_1_r39 : CRule where
  id := "integration.source_4_5_2_1_r39"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:39"
  x := "x"
  shape := .antiderivRec
  body := (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_v "m")) (Statements.Helpers.integrationRecovered_pow
    (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "d") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_v "n")))
  result := (Statements.Helpers.integrationRecovered_v "osrIntegral1")
  integrals := [("osrIntegral1", (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "a") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v
    "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_v "m")) (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "d") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "c") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v
    "x")))))) (Statements.Helpers.integrationRecovered_v "n"))) (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_pow (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))) (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "m") (Statements.Helpers.integrationRecovered_v "n"))) (Statements.Helpers.integrationRecovered_z
    (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [(.ne (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_v "c")) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1)) (Statements.Helpers.integrationRecovered_v "a")) (Statements.Helpers.integrationRecovered_v "d"))) (Statements.Helpers.integrationRecovered_z 0)), (Cond.int (Statements.Helpers.integrationRecovered_v
    "m")), (Cond.int (Statements.Helpers.integrationRecovered_v "n")), (.ge (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "m") (Statements.Helpers.integrationRecovered_v "n")) (Statements.Helpers.integrationRecovered_z (-2)))]
  priority := 104410
  description := "RUBI 4.5.2.1, source rule 39 (OSR legacy ID)"
  provenance := Statements.Helpers.integrationRecovered_source "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:39"
    "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#39" "4.16.1"

end

section
open OSR OSR.Calculus Filter Topology

def _root_.OSR.Handoff.Lp37TrigStationary.Helpers.stationary : Cond := .eq (.var "f") (.int 0)

def _root_.OSR.Handoff.Lp37TrigStationary.Helpers.regular : Cond := .ne (.app1 .cos (.var "e")) (.int 0)

end

end OSR.Toolkit
