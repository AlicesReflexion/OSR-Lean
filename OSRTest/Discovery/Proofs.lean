import OSRTest.Discovery.Stated

/-! Fixture proofs of `OSRTest/Discovery.lean` (the `proofs_module` of every fixture row). -/

namespace OSRTest.Discovery.Fix

open OSR OSR.Calculus

theorem good_v2_real : CRule.HoldsX good.heads good .real := OSRTest.CoreV2.r91n12_holds

/-- False for `a = 2`, `u = 1`: the result is off by a factor of `a`. -/
theorem bad_v2_counterexample_real : ¬ CRule.HoldsX bad.heads bad .real :=
  OSRTest.CoreV2.r91n12Wrong_refuted

/-- Must fail: the right name with the wrong type. -/
theorem wrongType_v2_real : CRule.HoldsX [] wrongType .real := OSRTest.CoreV2.r91n12_holds

-- Must fail: a counterexample without a docstring.
theorem noDoc_v2_counterexample_real : ¬ CRule.HoldsX noDoc.heads noDoc .real :=
  OSRTest.CoreV2.r91n12Wrong_refuted

/-- -/
theorem emptyDoc_v2_counterexample_real : ¬ CRule.HoldsX emptyDoc.heads emptyDoc .real :=
  OSRTest.CoreV2.r91n12Wrong_refuted

/-- Must fail: a v1 statement of a rule that is not v1. -/
theorem vacuous_real : True := trivial

/-- Must fail: a v1 statement of a rule with excluded points. -/
theorem excluded_real : excluded.Holds .real := by
  intro env _ t _
  exact ⟨.of_forall fun _ => trivial, by simpa [excluded, eval] using hasDerivAt_id' t⟩

end OSRTest.Discovery.Fix
