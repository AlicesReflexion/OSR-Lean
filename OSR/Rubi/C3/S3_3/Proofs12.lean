module

public import OSR.HeadSemantics
public import OSR.Rubi.C3.S3_3.Stated5
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule61_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" listRule61.conditions listRule61.body listRule61.result
        listRule61.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var
      "n")))))))
    (V' := derivative% {listRule61 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {listRule61 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "e")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule61, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * x)) (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * x)) (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * x)) (env "n" + -1) = P.pow (env "d" + (env "e" * x)) (env
      "n") * (env "d" + (env "e" * x))⁻¹ := by
    have := L.pow.pow_eq (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem listRule61_v2fractional_real : CRule.HoldsFX listRule61.heads listRule61 .real :=
  ⟨by simp [Supported, listRule61.heads, Heads.polyQ], fun E _ => listRule61_by_parts (.realWith
      E) (LogCalc.realWith E)⟩

end

end OSR.Rubi.S3_3
