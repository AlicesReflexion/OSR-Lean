# Code copied from lean-DLMF

- Source: <https://github.com/bjbraams/lean-DLMF>, commit
  `6f46232bc07d7b645a8a5003a94d2f6ec079dcdf`.
- Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
- License: Apache License, Version 2.0 ([LICENSE.md](LICENSE.md)). The rest of
  this repository is under the MIT license.

Nothing here depends on lean-DLMF's own dependencies (TauCeti, LeanCodes).

| File here | Copied from | What we changed |
|---|---|---|
| `SegmentPrimitive.lean` | `DLMFMathlib/Analysis/Complex/SegmentPrimitive.lean`: `mul_integral_comp_mul_eq_sub`, `hasDerivAt_mul_integral_comp_mul`; `DLMF/Core/Basic.lean`: `primitive`, `hasDerivAt_primitive`, `primitive_ofReal` | only these five declarations are kept; the namespace is `OSR.ThirdParty.LeanDLMF`; `primitive` is defined directly instead of through `segmentIntegral`, with the proofs adjusted; imports reduced |
| `LambertWLogMap.lean` | `DLMF/Elementary/Basic/LambertWLogMap.lean`, the whole file | the namespace is `OSR.ThirdParty.LeanDLMF`; `lambertRealUpper_spec` holds for all `x ≥ -1/e` (it required `x ≤ 0`) |
| `LambertWConstruction.lean` | `DLMF/Elementary/Basic/LambertWConstruction.lean`, up to `differentiableAt_lambertBranchValue_zero` | the namespace is `OSR.ThirdParty.LeanDLMF`; the results about the `-1` branch, the upper-side limits, and the later lemmas are left out; uses of `lambertRealUpper_spec` adapted |
