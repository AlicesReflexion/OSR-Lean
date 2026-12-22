module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_7.Stated5
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Phase

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule75_holdsF (K : PowerCalc I P) (A : PhaseCalc I ⟨"rubi1", "Atan2"⟩)
    (N : ∀ x y : 𝕜, x ≠ 0 → x ^ 2 + y ^ 2 ≠ 0) (R : ∀ x y : 𝕜, I.rootDefined (x ^ 2 + y ^ 2) 2) :
    AntiderivRecHoldsF I P "x" rule75.conditions rule75.body rule75.result rule75.integrals := by
  intro env hcs t hF
  simp [rule75, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, A.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  have h : env "c" ^ 2 + env "d" ^ 2 ≠ 0 := N _ _ (by tauto)
  simp only [add_assoc (I.ext.head _ _), A.sin_add _ _ _ h]
  exact ⟨⟨⟨R _ _, h⟩, hF⟩, fun Φ hΦ => hΦ⟩

theorem rule75_v2fractional_real :
    CRule.HoldsFX rule75.heads rule75 .real :=
  ⟨atan2_supported_real, fun E hE =>
    rule75_holdsF (PowerCalc.realWith E) (PhaseCalc.real hE)
      (fun x y h => by positivity)
      (fun x y => ⟨(intValue?_eq _ _).2 (by norm_num), by positivity⟩)⟩

end

end OSR.Rubi.S4_1_7
