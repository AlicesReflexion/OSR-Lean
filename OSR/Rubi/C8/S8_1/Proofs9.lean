module

public import OSR.Rubi.C8.S8_1.Proofs1
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: `Erfc[b x]/x` over ℝ on both sides of 0 (core v2 layout, docs/core-v2.md)

RUBI's result contains `ln(x)`, which over ℝ has a value for `x > 0` only. With `ln|x|` the formula
holds at every `x ≠ 0`. -/

namespace OSR.Rubi.S8_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule11` over ℝ with `ln|x|` instead of `ln(x)`: it holds on both sides of 0. -/
def rule11_corrected : CRule := {rule11 with
  id := rule11.id ++ "_corrected"
  result := (.app2 .add (.app1 .ln (.app1 .abs (.var "x"))) (.app2 .mul (.int (-1)) (.var "I1")))
  offCutReal := []
  offCutComplex := []}

noncomputable def rule11_corrected.heads : List OSR.HeadSem := [OSR.Heads.erf, OSR.Heads.erfc]

theorem rule11_corrected_v2fractional_real :
    CRule.HoldsFX rule11_corrected.heads rule11_corrected .real := by
  refine ⟨by simp [Supported, rule11_corrected.heads, Heads.erf, Heads.erfc],
    fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hG := IsErf.real (by simp [rule11_corrected.heads]) hE
  have hGc := IsErfc.real (by simp [rule11_corrected.heads]) hE
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v h => by
    simp [rule11_corrected, rule11, DefinedF, DefinedArgsF, evalF, evalArgsF, hGc.dom,
      K.pow_neg_one] at h
    exact K.ne_of_closed_neg_one h
  refine ⟨?_, fun Φ hΦ => ⟨hx0.mono fun v hv => ?_, ?_⟩⟩
  · simp only [rule11_corrected, rule11, List.mem_singleton, forall_eq]
    exact hx0.mono fun v hv => by
      simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hG.dom, hv]
  · simp [rule11_corrected, rule11, DefinedF, evalF, recEnv, absDefined_real, lnDefined_abs_real, hv]
  · have h1 := hΦ _ (List.mem_singleton.2 rfl)
    refine (((Real.hasDerivAt_log hx0.self_of_nhds).fun_add (h1.const_mul (-1))).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · simp [rule11_corrected, rule11, evalF, evalArgsF, hG.head, hGc.head, K.pow_neg_one, Heads.realErfc]
      ring
    · simp [rule11_corrected, rule11, evalF, recEnv, ln_abs_real]

end

end OSR.Rubi.S8_1
