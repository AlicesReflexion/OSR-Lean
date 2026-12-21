import OSRTest.Discovery.Stated

/-! Fixture of `OSRTest/Discovery.lean`: a correctly named and typed proof outside its rule's
proofs module. -/

namespace OSRTest.Discovery.Fix

open OSR OSR.Calculus

/-- Must fail: declared here, not in `OSRTest.Discovery.Proofs`. -/
theorem wrongModule_v2_real : CRule.HoldsX wrongModule.heads wrongModule .real :=
  OSRTest.CoreV2.r91n12_holds

end OSRTest.Discovery.Fix
