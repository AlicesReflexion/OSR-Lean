module

public import OSR.Rubi.C1.S1_1_3_2.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.3.2: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_1_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals :=
  L.monomial_rule "c" "m" "k" [] (by decide) (by decide) (.of_ratio L "n" (by decide))

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ =>
    rule10_holdsF (Laws.realWith E)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads], fun E _ =>
    rule10_holdsF (Laws.complexWith E)⟩

theorem rule11_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals :=
  L.monomial_rule "c" "m" "k" [] (by decide) (by decide) (.of_ratio_two L "n" (by decide))

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ =>
    rule11_holdsF (Laws.realWith E)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ =>
    rule11_holdsF (Laws.complexWith E)⟩

theorem rule81_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule81.conditions rule81.body rule81.result rule81.integrals :=
  L.monomial_rule "c" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rule81_v2fractional_real : CRule.HoldsFX rule81.heads rule81 .real :=
  ⟨by simp [Supported, rule81.heads], fun E _ =>
    rule81_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule81_v2fractional_complex : CRule.HoldsFX rule81.heads rule81 .complex :=
  ⟨by simp [Supported, rule81.heads], fun E _ =>
    rule81_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem rule82_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule82.conditions rule82.body rule82.result rule82.integrals :=
  L.monomial_rule "c" "m" "k" [] (by decide) (by decide) (.of_nint_two L A "n" (by decide))

theorem rule82_v2fractional_real : CRule.HoldsFX rule82.heads rule82 .real :=
  ⟨by simp [Supported, rule82.heads], fun E _ =>
    rule82_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule82_v2fractional_complex : CRule.HoldsFX rule82.heads rule82 .complex :=
  ⟨by simp [Supported, rule82.heads], fun E _ =>
    rule82_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem rule85_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule85.conditions rule85.body rule85.result rule85.integrals :=
  L.monomial_rule "c" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rule85_v2fractional_real : CRule.HoldsFX rule85.heads rule85 .real :=
  ⟨by simp [Supported, rule85.heads], fun E _ =>
    rule85_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule85_v2fractional_complex : CRule.HoldsFX rule85.heads rule85 .complex :=
  ⟨by simp [Supported, rule85.heads], fun E _ =>
    rule85_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem rule86_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule86.conditions rule86.body rule86.result rule86.integrals :=
  L.monomial_rule "c" "m" "k" [] (by decide) (by decide) (.of_nint_two L A "n" (by decide))

theorem rule86_v2fractional_real : CRule.HoldsFX rule86.heads rule86 .real :=
  ⟨by simp [Supported, rule86.heads], fun E _ =>
    rule86_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule86_v2fractional_complex : CRule.HoldsFX rule86.heads rule86 .complex :=
  ⟨by simp [Supported, rule86.heads], fun E _ =>
    rule86_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem rule106_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule106.conditions rule106.body rule106.result rule106.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n"))))
    (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))
    (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul
      (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))
    "p" "p" "p" "k" [] (by decide) (fun _ _ => ⟨rfl, rfl⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 0 rfl).2.2
      read_values at h1 hu hw ⊢
      obtain ⟨d, e⟩ := L.pow_double hu
      exact ⟨d, by rw [e]; linear_combination (-P.pow x (env "n")) * h1⟩

theorem rule106_v2fractional_real : CRule.HoldsFX rule106.heads rule106 .real :=
  ⟨by simp [Supported, rule106.heads], fun E _ => rule106_holdsF (Laws.realWith E) (.realWith E)⟩

end OSR.Rubi.S1_1_3_2
