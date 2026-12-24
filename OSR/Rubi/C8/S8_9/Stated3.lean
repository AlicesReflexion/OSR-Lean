module

public import OSR.HeadSemantics
public import OSR.Heads.ExpIntegralEi
public import OSR.Heads.IncompleteGamma
public import OSR.Heads.ProductLog
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.9 Product logarithm function: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_9

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.9 #14 -/
def rule14 : CRule where
  id := "integration.rubi_8_9_r14"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))])) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))]
  priority := 208055
  description := "RUBI 8.9 #14"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:14" "8 Special functions/8.9 Product logarithm function.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.productLog, OSR.Heads.expIntegralEi]

/-- RUBI 8.9 #18 -/
def rule18 : CRule where
  id := "integration.rubi_8_9_r18"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "p") (.int 1)), (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))])) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.int (-1))))
  independent := ["c", "a", "b", "p", "d"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))]
  priority := 208059
  description := "RUBI 8.9 #18"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:18" "8 Special functions/8.9 Product logarithm function.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.productLog, OSR.Heads.incompleteGamma]

/-- RUBI 8.9 #18 for `c < 0` and `p` that is not an integer. -/
def rule18_nondegenerate : CRule where
  id := "integration.rubi_8_9_r18_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "p") (.int 1)), (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))])) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.int (-1))))
  independent := ["c", "a", "b", "p", "d"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.int 0) (.var "c"),
    .nint (.var "p")]
  priority := 208059
  description := "RUBI 8.9 #18"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:18" "8 Special functions/8.9 Product logarithm function.m#18"

/-- The heads `rule18_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule18_nondegenerate.heads : List OSR.HeadSem := rule18.heads

/-- RUBI 8.9 #23 -/
def rule23 : CRule where
  id := "integration.rubi_8_9_r23"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:23"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))]))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1))))
  independent := ["a", "n", "p", "d"]
  conditions := [.int (.var "p"),
    .eq (.app2 .mul (.var "n") (.var "p")) (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))]
  priority := 208064
  description := "RUBI 8.9 #23"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:23" "8 Special functions/8.9 Product logarithm function.m#23"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.productLog, OSR.Heads.expIntegralEi]

/-- RUBI 8.9 #32 -/
def rule32 : CRule where
  id := "integration.rubi_8_9_r32"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:32"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.var "m") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "m"))) (.int (-1))))
  independent := ["m", "d", "a"]
  conditions := [.nint (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]
  priority := 208073
  description := "RUBI 8.9 #32"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:32" "8 Special functions/8.9 Product logarithm function.m#32"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := [OSR.Heads.productLog, OSR.Heads.incompleteGamma]

/-- RUBI 8.9 #32 for `a (m + 1) < 0`. -/
def rule32_nondegenerate : CRule where
  id := "integration.rubi_8_9_r32_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:32"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.var "m") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "m"))) (.int (-1))))
  independent := ["m", "d", "a"]
  conditions := [.nint (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .gt (.int 0) (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1)))]
  priority := 208073
  description := "RUBI 8.9 #32"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:32" "8 Special functions/8.9 Product logarithm function.m#32"

/-- The heads `rule32_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule32_nondegenerate.heads : List OSR.HeadSem := rule32.heads

/-- RUBI 8.9 #37 -/
def rule37 : CRule where
  id := "integration.rubi_8_9_r37"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:37"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))]))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1))))
  independent := ["m", "a", "n", "p", "d"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))]
  priority := 208078
  description := "RUBI 8.9 #37"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:37" "8 Special functions/8.9 Product logarithm function.m#37"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := [OSR.Heads.productLog, OSR.Heads.expIntegralEi]

/-- RUBI 8.9 #42 -/
def rule42 : CRule where
  id := "integration.rubi_8_9_r42"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:42"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.var "m") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.app2 .add (.var "m") (.var "p")))) (.int (-1))))
  independent := ["m", "c", "a", "p", "d"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]
  priority := 208083
  description := "RUBI 8.9 #42"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:42" "8 Special functions/8.9 Product logarithm function.m#42"

/-- The heads `rule42` uses, with their registered meanings. -/
noncomputable def rule42.heads : List OSR.HeadSem := [OSR.Heads.productLog, OSR.Heads.incompleteGamma]

/-- RUBI 8.9 #42 for `a (m + 1) < 0` and `m` that is not an integer. -/
def rule42_nondegenerate : CRule where
  id := "integration.rubi_8_9_r42_nondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:42"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.var "m") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.app2 .add (.var "m") (.var "p")))) (.int (-1))))
  independent := ["m", "c", "a", "p", "d"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.int 0) (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))),
    .nint (.var "m")]
  priority := 208083
  description := "RUBI 8.9 #42"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:42" "8 Special functions/8.9 Product logarithm function.m#42"

/-- The heads `rule42_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule42_nondegenerate.heads : List OSR.HeadSem := rule42.heads

end

end OSR.Rubi.S8_9
