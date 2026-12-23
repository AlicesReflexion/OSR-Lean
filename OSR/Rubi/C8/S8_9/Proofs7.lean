module

public import OSR.Rubi.C8.S8_9.Proofs2
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.9: `1/(x (d + d ProductLog[a x]))` over ℝ on both sides of 0 (core v2 layout, docs/core-v2.md)

RUBI's result contains `ln(ProductLog[a x])`, which over ℝ has a value for `a x > 0` only. With
`ln|ProductLog[a x]|` the formula holds wherever the integrand has a value: `a x > -1/e`, `x ≠ 0`. -/

namespace OSR.Rubi.S8_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule30` over ℝ with `ln|ProductLog[a x]|` instead of `ln(ProductLog[a x])`: it holds on both sides
of 0. -/
def rule30_corrected : CRule := {rule30 with
  id := rule30.id ++ "_corrected"
  result := (.app2 .mul (.app1 .ln (.app1 .abs (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.pow (.var "d") (.int (-1))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rule30_corrected.heads : List OSR.HeadSem := [OSR.Heads.productLog]

theorem rule30_corrected_v2fractional_real :
    CRule.HoldsFX rule30_corrected.heads rule30_corrected .real := by
  refine ⟨supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have wc := ProductLogCalc.real hE
  have hd := ne_of_condF hcs "d" (by simp [rule30_corrected, rule30])
  have ha := ne_of_condF hcs "a" (by simp [rule30_corrected, rule30])
  have hx : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ -Real.exp (-1) < env "a" * v := hF.mono fun v hv => by
    simp [rule30_corrected, rule30, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom,
      K.pow_neg_one] at hv
    refine ⟨?_, hv.1⟩
    rcases hv.2 with h | h
    · exact h.1
    · exact left_ne_zero_of_mul (K.ne_zero _ _ h)
  obtain ⟨ht, hD⟩ := hx.self_of_nhds
  have hW : ∀ v, v ≠ 0 ∧ -Real.exp (-1) < env "a" * v → Heads.realProductLog (env "a" * v) ≠ 0 :=
    fun v hv => wc.ne_zero _ hv.2 (mul_ne_zero ha hv.1)
  have h1 := wc.one_add_ne _ hD
  refine ⟨hx.mono fun v hv => ?_, ?_⟩
  · simpa [rule30_corrected, rule30, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hd, hv.2,
      absDefined_real, lnDefined_abs_real] using hW v hv
  · have h2 := ((Real.hasDerivAt_log (hW t ⟨ht, hD⟩)).comp t ((wc.deriv _ hD (hW t ⟨ht, hD⟩)).comp t
      ((hasDerivAt_id' t).const_mul (env "a")))).mul_const (env "d")⁻¹
    have hWt := hW t ⟨ht, hD⟩
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · simp only [rule30_corrected, rule30, evalF, evalArgsF, wc.head, K.pow_neg_one,
        Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
        Int.cast_one, Int.cast_neg]
      have h3 : env "d" + env "d" * Heads.realProductLog (env "a" * t) ≠ 0 := by
        rw [show env "d" + env "d" * Heads.realProductLog (env "a" * t) =
          env "d" * (1 + Heads.realProductLog (env "a" * t)) by ring]
        exact mul_ne_zero hd h1
      field_simp
    · simp [rule30_corrected, rule30, evalF, evalArgsF, wc.head, K.pow_neg_one, ln_abs_real]

end

end OSR.Rubi.S8_9
