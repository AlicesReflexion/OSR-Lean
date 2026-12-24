module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.4.1: a locally constant factor taken out of the integral (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_1

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.4 #74 -/
def rule44 : CRule where
  id := "integration.rubi_1_1_3_4_r74"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:74"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["a1", "b1", "non2", "p", "a2", "b2", "c", "d", "n", "q"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.app2 .mul (.var "b1") (.var "b2")) (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n"))))]
  priority := 203172
  description := "RUBI 1.1.3.4 #74"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:74" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#74"

/-- The heads `rule44` uses, with their registered meanings. -/
noncomputable def rule44.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.4 #75 -/
def rule45 : CRule where
  id := "integration.rubi_1_1_3_4_r75"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "e") (.pow (.var "x") (.var "n2")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "q"))))]
  independent := ["a1", "b1", "non2", "p", "a2", "b2", "c", "d", "n", "e", "n2", "q"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.app2 .mul (.var "b1") (.var "b2")) (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n"))))]
  priority := 203173
  description := "RUBI 1.1.3.4 #75"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:75" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#75"

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.5 #45 -/
def rule47 : CRule where
  id := "integration.rubi_1_1_3_5_r45"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e1") (.app2 .mul (.var "f1") (.pow (.var "x") (.var "n2")))) (.var "r"))) (.pow (.app2 .add (.var "e2") (.app2 .mul (.var "f2") (.pow (.var "x") (.var "n2")))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e1") (.app2 .mul (.var "f1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "r")]))))) (.pow (.app2 .add (.var "e2") (.app2 .mul (.var "f2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "r")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "e1") (.var "e2")) (.app2 .mul (.app2 .mul (.var "f1") (.var "f2")) (.pow (.var "x") (.var "n")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "r")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "e1") (.var "e2")) (.app2 .mul (.app2 .mul (.var "f1") (.var "f2")) (.pow (.var "x") (.var "n")))) (.var "r"))))]
  independent := ["a", "b", "n", "p", "c", "d", "q", "e1", "f1", "n2", "r", "e2", "f2"]
  conditions := [.int (.fn "k" (.args [(.var "r")])),
    .eq (.var "n2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "e2") (.var "f1")) (.app2 .mul (.var "e1") (.var "f2"))) (.int 0),
    .ne (.app2 .mul (.var "f1") (.var "f2")) (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "e1") (.var "e2")) (.app2 .mul (.app2 .mul (.var "f1") (.var "f2")) (.pow (.var "x") (.var "n"))))]
  priority := 203175
  description := "RUBI 1.1.3.5 #45"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:45" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#45"

/-- The heads `rule47` uses, with their registered meanings. -/
noncomputable def rule47.heads : List OSR.HeadSem := []

/-- RUBI 9.1 #22 -/
def rule14 : CRule where
  id := "integration.rubi_9_1_r22"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.app2 .add (.var "m") (.var "n")))))]
  independent := ["u", "a", "b", "v", "m", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .nint (.var "n")]
  priority := 203147
  description := "RUBI 9.1 #22"
  provenance := migrated "rubi:9 Miscellaneous/9.1 Integrand simplification rules:22" "9 Miscellaneous/9.1 Integrand simplification rules.m#22"

/-- RUBI 1.3.4 #13 -/
def rule67 : CRule where
  id := "integration.rubi_1_3_4_r13"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r")))))]
  independent := ["u", "e", "a", "b", "n", "q", "c", "d", "r", "p"]
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))]
  priority := 203192
  description := "RUBI 1.3.4 #13"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:13" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#13"

noncomputable def rule67.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #23 -/
def rule77 : CRule where
  id := "integration.rubi_1_3_4_r23"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "s"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "s"))) (.var "q"))) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "q") (.var "s")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "q") (.var "s")))))]
  independent := ["u", "e", "a", "b", "n", "r", "p", "f", "c", "d", "s", "q"]
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))]
  priority := 203202
  description := "RUBI 1.3.4 #23"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:23" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#23"

noncomputable def rule77.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #1 -/
def rule48_normalized : CRule where
  id := "integration.rubi_1_3_4_norm_r1"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "q"))) (.var "p")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "p") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "p") (.var "q")))))]
  independent := ["u", "c", "d", "a", "b", "q", "p"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 203176
  description := "RUBI 1.3.4 #1"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:1" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#1"

noncomputable def rule48_normalized.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #2 -/
def rule49_normalized : CRule where
  id := "integration.rubi_1_3_4_norm_r2"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "q"))) (.var "p")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.var "q")))))]
  independent := ["u", "c", "d", "a", "b", "n", "q", "p"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 203177
  description := "RUBI 1.3.4 #2"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:2" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#2"

noncomputable def rule49_normalized.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #3 -/
def rule50_normalized : CRule where
  id := "integration.rubi_1_3_4_norm_r3"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q")))))]
  independent := ["u", "c", "a", "b", "n", "q", "p"]
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  priority := 203178
  description := "RUBI 1.3.4 #3"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:3" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#3"

noncomputable def rule50_normalized.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #4 -/
def rule51_normalized : CRule where
  id := "integration.rubi_1_3_4_norm_r4"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "p") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "p") (.var "q")))))]
  independent := ["u", "c", "a", "b", "n", "q", "p"]
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1)))))]
  priority := 203179
  description := "RUBI 1.3.4 #4"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:4" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#4"

noncomputable def rule51_normalized.heads : List OSR.HeadSem := []

def rule18 : CRule where
  id := "integration.release4173_1_4_1_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:18"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "j")))) (.var "p"))
  result := .app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.pow (.var "d") (.int (-1)))) (.var "m")) (.var "I1")
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.var "m"))))]
  conditions := [.eq (.var "j") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "p") (.app2 .mul (.int (-1)) (.var "m")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0),
    .or (.int (.var "m")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "m")) (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int (-1)))) (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int (-1)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "j", "m", "n", "p", "u"]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n"))))]
  priority := 2053
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#18", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

noncomputable def rule18.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_4_1
