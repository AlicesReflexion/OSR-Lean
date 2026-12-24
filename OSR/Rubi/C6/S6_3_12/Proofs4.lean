module

public import OSR.Rubi.C6.S6_3_12.Proofs3
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.12: `(d + e x) coth(a + b x + c x²)` over ℝ, with `ln|sinh(…)|` in the result -/

namespace OSR.Rubi.S6_3_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `ln|sinh(a + b x + c x²)|` in place of `ln(sinh(a + b x + c x²))`: it has a value for both signs of `sinh`. -/
def rule4_bothSigns : CRule := {rule4 with
  id := rule4.id ++ "_both_signs"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .abs (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  conditions := [.ne (.var "c") (.int 0)]
  offCutComplex := []}

noncomputable def rule4_bothSigns.heads : List OSR.HeadSem := []

theorem rule4_bothSigns_v2fractional_real : CRule.HoldsFX rule4_bothSigns.heads rule4_bothSigns .real := by
  refine ⟨by simp [Supported, rule4_bothSigns.heads], fun E _ env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have fc := FunCalc.realWith E
  simp [rule4_bothSigns, rule4, CondF, DefinedF, evalF, recEnv, K.pow_two, K.pow_neg_one, ln_abs_real,
    absDefined_real, lnDefined_abs_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hs : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).fn .sinh (a + b * v + c * v ^ 2) ≠ 0 :=
    hF.mono fun v h => fc.coth_ne _ h
  refine ⟨hF, fun Φ hΦ => ⟨⟨⟨.of_forall fun _ => fc.sinh_def _, hs⟩, .inl hcs⟩, ?_⟩⟩
  have h0 := hs.self_of_nhds
  have hX := chain (f := fun v => (Interp.real.withExt E).fn .sinh (a + b * v + c * v ^ 2))
    (Real.hasDerivAt_log h0) (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sinh _) (hasDerivAt_quadratic a b c t))
  refine (((hX.const_mul e).mul_const _).fun_add (hΦ.const_mul _)).congr_deriv ?_
  simp only [fc.coth_eq]
  clear hX hΦ hs hF
  generalize (Interp.real.withExt E).fn .cosh (a + b * t + c * t ^ 2) = C at *
  generalize (Interp.real.withExt E).fn .sinh (a + b * t + c * t ^ 2) = Z at *
  field_simp
  ring

end

end OSR.Rubi.S6_3_12
