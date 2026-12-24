module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 2.1: a rule with a power of a power of `d + e x`, over ℝ

Over ℝ the result has a value for negative `d + e x` only if the exponent of `d + e x` is an integer. -/

namespace OSR.Rubi.S2_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.1 #14, where the power of `d + e x` has a value over ℝ. -/
def listRule14_nondegenerate : CRule where
  id := "integration.rubi_2_1_r14_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "k")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "k")) (.var "m")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "k") (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "k") (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "k", "m", "a", "b", "F", "g", "v0", "v1", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "v1") (.int 0),
    .nint (.var "m"),
    .or (.nint (.app2 .mul (.var "k") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.var "k") (.var "m")))]
  priority := 203306
  description := "RUBI 2.1 #14"
  provenance := migratedList "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:14" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#14"

/-- The heads `listRule14_nondegenerate` uses, with their registered meanings. -/
noncomputable def listRule14_nondegenerate.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S2_1
