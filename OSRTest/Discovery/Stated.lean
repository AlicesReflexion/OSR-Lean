import OSRTest.CoreV2

/-! Fixture rules of `OSRTest/Discovery.lean` (statements only, like a generated
`Stated` module).  Each rule is a test rule of `OSRTest/CoreV2.lean` under a new identifier. -/

namespace OSRTest.Discovery.Fix

open OSR OSR.Calculus

/-- Proved by `good_v2_real`. -/
def good : CRule := { OSRTest.CoreV2.r91n12 with id := "test.good", independent := ["a", "u"] }
def good.heads : List HeadSem := []

/-- Refuted by `bad_v2_counterexample_real`, with a docstring. -/
def bad : CRule := { OSRTest.CoreV2.r91n12Wrong with id := "test.bad", independent := ["a", "u"] }
def bad.heads : List HeadSem := []

/-- `wrongType_v2_real` has the right name and the wrong type. -/
def wrongType : CRule := { OSRTest.CoreV2.r91n12 with id := "test.wrong_type", independent := ["a", "u"] }
def wrongType.heads : List HeadSem := []

/-- `wrongModule_v2_real` has the right type in the wrong module. -/
def wrongModule : CRule := { OSRTest.CoreV2.r91n12 with id := "test.wrong_module", independent := ["a", "u"] }
def wrongModule.heads : List HeadSem := []

/-- `noDoc_v2_counterexample_real` has no docstring. -/
def noDoc : CRule := { OSRTest.CoreV2.r91n12Wrong with id := "test.no_doc", independent := ["a", "u"] }
def noDoc.heads : List HeadSem := []

/-- `emptyDoc_v2_counterexample_real` has a blank docstring. -/
def emptyDoc : CRule := { OSRTest.CoreV2.r91n12Wrong with id := "test.empty_doc", independent := ["a", "u"] }
def emptyDoc.heads : List HeadSem := []

/-- Not v1 (a function metavariable), with a v1 `Holds` theorem `vacuous_real`. -/
def vacuous : CRule := { OSRTest.CoreV2.r91n12 with id := "test.vacuous", independent := ["a", "u"] }

/-- Not v1 (excluded points), with a true v1 `Holds` theorem `excluded_real`, which says nothing
about the excluded points. -/
def excluded : CRule where
  id := "test.excluded"
  shape := .antideriv
  x := "x"
  body := .int 1
  result := .var "x"
  excluded := [.var "x"]
  priority := 0
  description := "excluded points test"
  provenance := Helpers.migrated "excluded-points-test"

/-- `∫ 1 dx = x`, stated over ℝ only where `x x > 0`: the point `0` is left out, and
`offCutThin_offCutThin_real` proves that this is no interval. -/
def offCutThin : CRule where
  id := "test.off_cut_thin"
  shape := .antideriv
  x := "x"
  body := .int 1
  result := .var "x"
  offCutReal := [.app2 .mul (.var "x") (.var "x")]
  priority := 0
  description := "branch cuts test"
  provenance := Helpers.migrated "branch-cuts-test"
def offCutThin.heads : List HeadSem := []

/-- The same where `x > 0`: an interval is left out, and the rule is proved on part of the domain. -/
def offCutHalf : CRule :=
  { offCutThin with id := "test.off_cut_half", offCutReal := [.var "x"] }
def offCutHalf.heads : List HeadSem := []

/-- `offCutHalfWrong_offCutThin_real` says only that some interval is left. -/
def offCutHalfWrong : CRule := { offCutHalf with id := "test.off_cut_half_wrong" }
def offCutHalfWrong.heads : List HeadSem := []

/-- `offCutUnproved_offCutThin_real` goes with no proof of the rule. -/
def offCutUnproved : CRule := { offCutThin with id := "test.off_cut_unproved" }
def offCutUnproved.heads : List HeadSem := []

/-- `∫ ln x = ln (-x)` (wrong, of course): no `x` has a real value of both sides, which
`noCommon_no_common_real_domain` proves. -/
def noCommon : CRule where
  id := "test.no_common"
  x := "x"
  shape := .antideriv
  body := .app1 .ln (.var "x")
  result := .app1 .ln (.app2 .mul (.int (-1)) (.var "x"))
  description := "Two sides that never both have a real value."
  priority := 0
  provenance := OSRTest.CoreV2.r91n12.provenance

/-- `noCommonWrong_no_common_real_domain` has the wrong type. -/
def noCommonWrong : CRule := { noCommon with id := "test.no_common_wrong" }

end OSRTest.Discovery.Fix

-- The fixture rules pass the exporter's checks of a rule's value.
#guard OSRTest.Discovery.Fix.good.recOk && OSRTest.Discovery.Fix.bad.recOk
