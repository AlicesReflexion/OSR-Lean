module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_5.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TrigUnknown

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_5

/-! An unknown function of a trigonometric or hyperbolic function. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule83_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule83.x rule83.conditions rule83.body rule83.result
      rule83.integrals rule83.substs :=
  antiderivSubstHoldsF_unknown_alone K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.half (e := "e") K ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int 2) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_alone K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by
          push_cast
          field_simp)
      ⟩

theorem rule83_v2fractional_real : CRule.HoldsFX rule83.heads rule83 .real :=
  ⟨by simp [Supported, rule83.heads], fun E _ =>
    rule83_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule83_v2fractional_complex : CRule.HoldsFX rule83.heads rule83 .complex :=
  ⟨by simp [Supported, rule83.heads], fun E _ =>
    rule83_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem listRule72_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P listRule72.x listRule72.conditions listRule72.body listRule72.result
      listRule72.integrals listRule72.substs :=
  antiderivSubstHoldsF_unknown_alone K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.half (e := "e") K ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int 2) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_alone K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by
          push_cast
          field_simp)
      ⟩

theorem listRule72_v2fractional_real : CRule.HoldsFX listRule72.heads listRule72 .real :=
  ⟨by simp [Supported, listRule72.heads], fun E _ =>
    listRule72_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem listRule72_v2fractional_complex : CRule.HoldsFX listRule72.heads listRule72 .complex :=
  ⟨by simp [Supported, listRule72.heads], fun E _ =>
    listRule72_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

end OSR.Rubi.S4_7_5
