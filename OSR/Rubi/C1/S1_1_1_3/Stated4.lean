module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_1_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.3 #5 -/
def rule5 : CRule where
  id := "integration.release4173_1_1_1_3_r5"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "n", "e", "f", "p"]
  conditions := [.or (.or (.int (.var "n")) (.eq (.var "p") (.int 1))) (.gt (.var "p") (.int 0)),
    .or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.gt (.var "p") (.int 0)),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "a")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "b")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "c")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "d")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "e")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "f")),
    .or (.int (.var "p")) (.eq (.var "p") (.int 1)),
    .or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.gt (.var "p") (.int 0)),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "a")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "b")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "c")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "d")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "e")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "f")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200112
  description := "Rubi 4.17.3.0 1.1.1.3 #5"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#5"

/-- Rubi 4.17.3.0 1.1.1.3 #17 -/
def rule17 : CRule where
  id := "integration.release4173_1_1_1_3_r17"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.fn "k" (.args [(.var "p")])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))]
  independent := ["c", "d", "n", "e", "f", "p", "a", "b"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .rat (.var "p"),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 200124
  description := "Rubi 4.17.3.0 1.1.1.3 #17"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := []

/-- RUBI 1.1.1.3 #5 -/
def listRule5 : CRule where
  id := "integration.rubi_1_1_1_3_r5"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "n", "e", "f", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .or (.or (.int (.var "n")) (.eq (.var "p") (.int 1))) (.gt (.var "p") (.int 0)),
    .or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.gt (.var "p") (.int 0)),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "a")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "b")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "c")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "d")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "e")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "n")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "f")),
    .or (.int (.var "p")) (.eq (.var "p") (.int 1)),
    .or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.gt (.var "p") (.int 0)),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "a")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "b")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "c")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "d")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "e")),
    .or (.or (.or (.or (.or (.gt (.int 0) (.var "p")) (.eq (.var "p") (.int 1))) (.nint (.var "n"))) (.ge (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "p")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 2)))))) (.ge (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0))) (.rat (.var "f")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200189
  description := "RUBI 1.1.1.3 #5"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:5" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#5"

/-- RUBI 1.1.1.3 #16 -/
def listRule16 : CRule where
  id := "integration.rubi_1_1_1_3_r16"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.fn "k" (.args [(.var "p")])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))]
  independent := ["c", "d", "n", "e", "f", "p", "a", "b"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .rat (.var "p"),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 200200
  description := "RUBI 1.1.1.3 #16"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:16" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#16"

/-- The heads `listRule16` uses, with their registered meanings. -/
noncomputable def listRule16.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_1_1_3
