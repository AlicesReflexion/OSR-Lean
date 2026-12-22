module

public import OSR.HeadSemantics
public import OSR.Heads.AppellF1
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_1_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.3 #73 -/
def rule73 : CRule where
  id := "integration.release4173_1_1_1_3_r73"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:73"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "n")) (.pow (.var "e") (.var "p"))) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "x")) (.pow (.var "e") (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "c") (.int 0),
    .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200176
  description := "Rubi 4.17.3.0 1.1.1.3 #73"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#73"

/-- The heads `rule73` uses, with their registered meanings. -/
noncomputable def rule73.heads : List OSR.HeadSem := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 release #73 for `p` that is not a negative integer. -/
def rule73_nondegenerate : CRule where
  id := "integration.release4173_1_1_1_3_r73_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:73"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "n")) (.pow (.var "e") (.var "p"))) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "x")) (.pow (.var "e") (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "c") (.int 0),
    .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0))]
  priority := 200176
  description := "Rubi 4.17.3.0 1.1.1.3 #73"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#73"

/-- The heads `rule73_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule73_nondegenerate.heads : List OSR.HeadSem := rule73.heads

/-- Rubi 4.17.3.0 1.1.1.3 #74 -/
def rule74 : CRule where
  id := "integration.release4173_1_1_1_3_r74"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:74"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200177
  description := "Rubi 4.17.3.0 1.1.1.3 #74"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#74"

/-- The heads `rule74` uses, with their registered meanings. -/
noncomputable def rule74.heads : List OSR.HeadSem := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 release #74 for `p` that is not a negative integer and `d e - c f ≠ 0`. -/
def rule74_nondegenerate : CRule where
  id := "integration.release4173_1_1_1_3_r74_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:74"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)]
  priority := 200177
  description := "Rubi 4.17.3.0 1.1.1.3 #74"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#74"

/-- The heads `rule74_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule74_nondegenerate.heads : List OSR.HeadSem := rule74.heads

/-- Rubi 4.17.3.0 1.1.1.3 #76 -/
def rule76 : CRule where
  id := "integration.release4173_1_1_1_3_r76"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:76"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .int (.var "p"),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200179
  description := "Rubi 4.17.3.0 1.1.1.3 #76"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#76"

/-- The heads `rule76` uses, with their registered meanings. -/
noncomputable def rule76.heads : List OSR.HeadSem := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 release #76 for `p ≥ 0` and `b e - a f ≠ 0`. -/
def rule76_nondegenerate : CRule where
  id := "integration.release4173_1_1_1_3_r76_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:76"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .int (.var "p"),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ge (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  priority := 200179
  description := "Rubi 4.17.3.0 1.1.1.3 #76"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#76"

/-- The heads `rule76_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule76_nondegenerate.heads : List OSR.HeadSem := rule76.heads

/-- Rubi 4.17.3.0 1.1.1.3 #78 -/
def rule78 : CRule where
  id := "integration.release4173_1_1_1_3_r78"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:78"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .nint (.var "p"),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200181
  description := "Rubi 4.17.3.0 1.1.1.3 #78"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#78"

/-- The heads `rule78` uses, with their registered meanings. -/
noncomputable def rule78.heads : List OSR.HeadSem := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 #61 -/
def listRule61 : CRule where
  id := "integration.rubi_1_1_1_3_r61"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:61"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "n")) (.pow (.var "e") (.var "p"))) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "x")) (.pow (.var "e") (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "c") (.int 0),
    .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200245
  description := "RUBI 1.1.1.3 #61"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:61" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#61"

/-- The heads `listRule61` uses, with their registered meanings. -/
noncomputable def listRule61.heads : List OSR.HeadSem := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 #61 for `p` that is not a negative integer. -/
def listRule61_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_3_r61_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:61"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "n")) (.pow (.var "e") (.var "p"))) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "x")) (.pow (.var "e") (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "c") (.int 0),
    .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0))]
  priority := 200245
  description := "RUBI 1.1.1.3 #61"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:61" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#61"

/-- The heads `listRule61_nondegenerate` uses, with their registered meanings. -/
noncomputable def listRule61_nondegenerate.heads : List OSR.HeadSem := listRule61.heads

/-- RUBI 1.1.1.3 #62 -/
def listRule62 : CRule where
  id := "integration.rubi_1_1_1_3_r62"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:62"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200246
  description := "RUBI 1.1.1.3 #62"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:62" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#62"

/-- The heads `listRule62` uses, with their registered meanings. -/
noncomputable def listRule62.heads : List OSR.HeadSem := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 #62 for `p` that is not a negative integer and `d e - c f ≠ 0`. -/
def listRule62_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_3_r62_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:62"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)]
  priority := 200246
  description := "RUBI 1.1.1.3 #62"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:62" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#62"

/-- The heads `listRule62_nondegenerate` uses, with their registered meanings. -/
noncomputable def listRule62_nondegenerate.heads : List OSR.HeadSem := listRule62.heads

/-- RUBI 1.1.1.3 #64 -/
def listRule64 : CRule where
  id := "integration.rubi_1_1_1_3_r64"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:64"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .int (.var "p"),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200248
  description := "RUBI 1.1.1.3 #64"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:64" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#64"

/-- The heads `listRule64` uses, with their registered meanings. -/
noncomputable def listRule64.heads : List OSR.HeadSem := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 #64 for `p ≥ 0` and `b e - a f ≠ 0`. -/
def listRule64_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_3_r64_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:64"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .int (.var "p"),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ge (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  priority := 200248
  description := "RUBI 1.1.1.3 #64"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:64" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#64"

/-- The heads `listRule64_nondegenerate` uses, with their registered meanings. -/
noncomputable def listRule64_nondegenerate.heads : List OSR.HeadSem := listRule64.heads

/-- RUBI 1.1.1.3 #66 -/
def listRule66 : CRule where
  id := "integration.rubi_1_1_1_3_r66"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:66"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .nint (.var "p"),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 200250
  description := "RUBI 1.1.1.3 #66"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:66" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#66"

/-- The heads `listRule66` uses, with their registered meanings. -/
noncomputable def listRule66.heads : List OSR.HeadSem := [OSR.Heads.appellF1]

end

end OSR.Rubi.S1_1_1_3
