module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C8.S8_1.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S8_1

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule68_v2fractional_real : CRule.HoldsFX rule68.heads rule68 .real :=
  ⟨by simp [Supported, rule68.heads], fun E _ =>
    antiderivSubstHoldsF_linear (PowerCalc.realWith E) "d" "e" rfl rfl (List.mem_of_getElem? (i := 4) rfl)⟩

theorem rule68_v2fractional_complex : CRule.HoldsFX rule68.heads rule68 .complex :=
  ⟨by simp [Supported, rule68.heads], fun E _ =>
    antiderivSubstHoldsF_linear (PowerCalc.complexWith E) "d" "e" rfl rfl (List.mem_of_getElem? (i := 4) rfl)⟩

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule69_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule69.x rule69.conditions rule69.body rule69.result
      rule69.integrals rule69.substs :=
  antiderivSubstHoldsF_affine K "d" "e" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 8) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear_div K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    rfl (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 7) rfl)))) (.var rfl) (by decide)) (.fn _
    (.cons (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl)
    (.pow .linear_self (.var rfl) (by decide))))))) .nil))

theorem rule69_v2fractional_real : CRule.HoldsFX rule69.heads rule69 .real :=
  ⟨by simp [Supported, rule69.heads], fun E _ =>
    rule69_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule69_v2fractional_complex : CRule.HoldsFX rule69.heads rule69 .complex :=
  ⟨by simp [Supported, rule69.heads], fun E _ =>
    rule69_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

end OSR.Rubi.S8_1
