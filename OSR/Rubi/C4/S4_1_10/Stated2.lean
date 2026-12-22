module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.10 (c+d x)^m (a+b sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_10

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.10 #9 -/
def rule9 : CRule where
  id := "integration.rubi_4_1_10_r9"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .cos (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))]
  independent := ["e", "f", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204512
  description := "RUBI 4.1.10 #9"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:9" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := []

/-- RUBI 4.1.10 #10 -/
def rule10 : CRule where
  id := "integration.rubi_4_1_10_r10"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .sin (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))]
  independent := ["e", "f", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204513
  description := "RUBI 4.1.10 #10"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:10" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := []

/-- RUBI 4.1.10 #11 -/
def rule11 : CRule where
  id := "integration.rubi_4_1_10_r11"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1))))) (.var "I1")) (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .cos (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["e", "f", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204514
  description := "RUBI 4.1.10 #11"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:11" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := []

/-- RUBI 4.1.10 #12 -/
def rule12 : CRule where
  id := "integration.rubi_4_1_10_r12"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.var "k") (.const .pi))) (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi)))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "k")) (.const .pi)))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))]
  independent := ["c", "d", "m", "e", "k", "f"]
  conditions := [.int (.app2 .mul (.int 2) (.var "k")),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204515
  description := "RUBI 4.1.10 #12"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:12" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.10 #13 -/
def rule13 : CRule where
  id := "integration.rubi_4_1_10_r13"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))]
  independent := ["c", "d", "m", "e", "f"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204516
  description := "RUBI 4.1.10 #13"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:13" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.10 #17 -/
def rule17 : CRule where
  id := "integration.rubi_4_1_10_r17"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))))]
  independent := ["c", "d", "m", "e", "f", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .or (.nrat (.var "m")) (.ge (.var "m") (.int (-1))),
    .or (.nrat (.var "m")) (.gt (.int 1) (.var "m"))]
  priority := 204520
  description := "RUBI 4.1.10 #17"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:17" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := []

/-- RUBI 4.1.10 #18 -/
def rule18 : CRule where
  id := "integration.rubi_4_1_10_r18"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "n")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))))]
  independent := ["c", "d", "m", "e", "f", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ge (.var "m") (.int (-2)),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204521
  description := "RUBI 4.1.10 #18"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:18" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := []

/-- RUBI 4.1.10 #24 -/
def rule24 : CRule where
  id := "integration.rubi_4_1_10_r24"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int 2) (.var "a")) (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app1 .sin (.app2 .add (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.const .pi)) (.pow (.app2 .mul (.int 4) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.const .pi)) (.pow (.app2 .mul (.int 4) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["c", "d", "m", "a", "b", "e", "f", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "n") (.int 0)) (.int (.var "m")),
    .or (.gt (.var "n") (.int 0)) (.gt (.var "m") (.int 0)),
    .int (.fn "k" (.args [(.var "n")])),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204527
  description := "RUBI 4.1.10 #24"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:24" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#24"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := []

/-- RUBI 4.1.10 #25 -/
def rule27 : CRule where
  id := "integration.rubi_4_1_10_r25"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.var "k") (.const .pi))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.int 0) (.app2 .mul (.var "fz") (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.const .pi)) (.app2 .add (.var "k") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.const .pi)) (.app2 .add (.var "k") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi)))) (.app1 .exp (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x"))))))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b", "e", "k", "f", "fz"]
  conditions := [.int (.app2 .mul (.int 2) (.var "k")),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204528
  description := "RUBI 4.1.10 #25"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:25" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#25"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.10 #26 -/
def rule28 : CRule where
  id := "integration.rubi_4_1_10_r26"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.var "k") (.const .pi))) (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .add (.var "k") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .add (.var "k") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi)))) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b", "e", "k", "f"]
  conditions := [.int (.app2 .mul (.int 2) (.var "k")),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204529
  description := "RUBI 4.1.10 #26"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:26" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#26"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.10 #27 -/
def rule31 : CRule where
  id := "integration.rubi_4_1_10_r27"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.int 0) (.app2 .mul (.var "fz") (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x")))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app1 .exp (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x"))))))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b", "e", "f", "fz"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204530
  description := "RUBI 4.1.10 #27"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:27" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#27"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.10 #28 -/
def rule32 : CRule where
  id := "integration.rubi_4_1_10_r28"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204531
  description := "RUBI 4.1.10 #28"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:28" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#28"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

end

end OSR.Rubi.S4_1_10
