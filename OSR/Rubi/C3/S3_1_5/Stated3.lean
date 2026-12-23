module

public import OSR.HeadSemantics
public import OSR.Heads.PolyLog
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.1.5 u (a+b log(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_1_5

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.1.5 #32 -/
def rule46 : CRule where
  id := "integration.rubi_3_1_5_r32"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.var "x") (.var "m")))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "m") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.var "m") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.var "x") (.var "m")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .mul (.var "d") (.var "e")) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203527
  description := "RUBI 3.1.5 #32"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:32" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#32"

/-- The heads `rule46` uses, with their registered meanings. -/
noncomputable def rule46.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 3.1.5 #36 -/
def rule53 : CRule where
  id := "integration.rubi_3_1_5_r36"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "x")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.app2 .mul (.app2 .mul (.var "x") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.var "I1"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "q")) (.var "I2")))
  integrals := [("I1", (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["k", "e", "q", "a", "b", "c", "n"]
  conditions := [.int (.var "k"),
    .gt (.var "k") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203534
  description := "RUBI 3.1.5 #36"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:36" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#36"

/-- The heads `rule53` uses, with their registered meanings. -/
noncomputable def rule53.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 3.1.5 #37 -/
def rule54 : CRule where
  id := "integration.rubi_3_1_5_r37"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.fn "k" (.args [(.var "x")])), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.fn "k" (.args [(.var "x")])), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["e", "q", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203535
  description := "RUBI 3.1.5 #37"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:37" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#37"

/-- The heads `rule54` uses, with their registered meanings. -/
noncomputable def rule54.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 3.1.5 #38 -/
def rule55 : CRule where
  id := "integration.rubi_3_1_5_r38"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "q") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "q") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["k", "e", "q", "a", "b", "c", "n", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203536
  description := "RUBI 3.1.5 #38"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:38" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#38"

/-- The heads `rule55` uses, with their registered meanings. -/
noncomputable def rule55.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 3.1.5 #39 -/
def rule56 : CRule where
  id := "integration.rubi_3_1_5_r39"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "q")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "x") (.int (-1)))))]
  independent := ["k", "e", "q", "a", "b", "c", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203537
  description := "RUBI 3.1.5 #39"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:39" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#39"

/-- The heads `rule56` uses, with their registered meanings. -/
noncomputable def rule56.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 3.1.5 #40 -/
def rule57 : CRule where
  id := "integration.rubi_3_1_5_r40"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.pow (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "q")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["d", "m", "k", "e", "q", "a", "b", "c", "n"]
  conditions := [.int (.var "k"),
    .gt (.var "k") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203538
  description := "RUBI 3.1.5 #40"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:40" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#40"

/-- The heads `rule57` uses, with their registered meanings. -/
noncomputable def rule57.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 3.1.5 #40 for `m ≠ -1`. -/
def rule57_nondegenerate : CRule where
  id := "integration.rubi_3_1_5_r40_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.pow (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "q")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["d", "m", "k", "e", "q", "a", "b", "c", "n"]
  conditions := [.int (.var "k"),
    .gt (.var "k") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203538
  description := "RUBI 3.1.5 #40"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:40" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#40"

/-- The heads `rule57_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule57_nondegenerate.heads : List OSR.HeadSem := rule57.heads

/-- RUBI 3.1.5 #41 -/
def rule58 : CRule where
  id := "integration.rubi_3_1_5_r41"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.fn "k" (.args [(.var "x")])), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.fn "k" (.args [(.var "x")])), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["d", "m", "e", "q", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203539
  description := "RUBI 3.1.5 #41"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:41" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#41"

/-- The heads `rule58` uses, with their registered meanings. -/
noncomputable def rule58.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

end

end OSR.Rubi.S3_1_5
