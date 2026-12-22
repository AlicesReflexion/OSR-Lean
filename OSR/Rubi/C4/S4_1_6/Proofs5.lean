module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_6.Stated3
public import OSR.Toolkit.Phase
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_6

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `a + √(b² + c²) cos (u - Atan2[b, c])` is `a + b cos u + c sin u`. -/
theorem phase_eq (A : PhaseCalc I ⟨"rubi1", "Atan2"⟩) {b c : 𝕜} (h : b ^ 2 + c ^ 2 ≠ 0) (a u : 𝕜) :
    a + I.root (b ^ 2 + c ^ 2) 2 * I.cos (u + -I.ext.head ⟨"rubi1", "Atan2"⟩ [b, c]) =
      a + b * I.cos u + c * I.sin u := by
  rw [A.cos_sub _ _ _ h, add_assoc]

theorem rule4_holdsF (K : PowerCalc I P) (A : PhaseCalc I ⟨"rubi1", "Atan2"⟩)
    (N : ∀ x y : 𝕜, x ≠ 0 → x ^ 2 + y ^ 2 ≠ 0) (R : ∀ x y : 𝕜, I.rootDefined (x ^ 2 + y ^ 2) 2) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, A.dom, K.pow_two,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have h : b ^ 2 + c ^ 2 ≠ 0 := N _ _ (by tauto)
  simp only [phase_eq A h]
  exact ⟨⟨⟨⟨R _ _, h⟩, hF.1⟩, hF.2⟩, fun Φ hΦ => hΦ⟩

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨atan2_supported_real, fun E hE => rule4_holdsF (PowerCalc.realWith E) (PhaseCalc.real hE)
    (fun x y h => by positivity)
    (fun x y => ⟨(intValue?_eq _ _).2 (by norm_num), by positivity⟩)⟩

theorem rule7_holdsF (K : PowerCalc I P) (A : PhaseCalc I ⟨"rubi1", "Atan2"⟩) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, A.dom, K.pow_two] at hcs hF ⊢
  simp only [phase_eq A hcs.1]
  exact ⟨⟨⟨hcs.2.1.1, hcs.1⟩, hF⟩, fun Φ hΦ => hΦ⟩

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨atan2_supported_real, fun E hE => rule7_holdsF (PowerCalc.realWith E) (PhaseCalc.real hE)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨atan2_supported_complex, fun E hE =>
    rule7_holdsF (PowerCalc.complexWith E) (PhaseCalc.complex hE)⟩

theorem rule17_holdsF (K : PowerCalc I P) (A : PhaseCalc I ⟨"rubi1", "Atan2"⟩) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, A.dom, K.pow_two,
    K.pow_neg_one] at hcs hF ⊢
  simp only [phase_eq A hcs.1]
  exact ⟨⟨⟨⟨hcs.2.1.1, hcs.1⟩, hF.1⟩, hF.2⟩, fun Φ hΦ => hΦ⟩

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨atan2_supported_real, fun E hE => rule17_holdsF (PowerCalc.realWith E) (PhaseCalc.real hE)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨atan2_supported_complex, fun E hE =>
    rule17_holdsF (PowerCalc.complexWith E) (PhaseCalc.complex hE)⟩

end

end OSR.Rubi.S4_1_6
