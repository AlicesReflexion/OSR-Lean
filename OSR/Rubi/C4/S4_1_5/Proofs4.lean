module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_5.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Phase

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_holdsF (K : PowerCalc I P) (A : PhaseCalc I ⟨"rubi1", "Atan2"⟩)
    (B : ScaledPow I P) (h2 : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, A.dom, K.pow_two,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have hr : I.lt 0 (a ^ 2 + b ^ 2) := by tauto
  have h := B.ne _ hr
  simp only [← A.cos_sub a b _ h, B.dom _ _ _ hr] at hF ⊢
  rw [B.pow _ _ _ hr hF.self_of_nhds]
  have h1 := B.base _ (n * 2⁻¹) hr
  exact ⟨⟨h, hF⟩, fun Φ hΦ => ⟨⟨Or.inl h2, h1⟩, hΦ.const_mul _⟩⟩

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨atan2_supported_real, fun E hE =>
    rule7_holdsF (PowerCalc.realWith E) (PhaseCalc.real hE) (ScaledPow.real E)
      two_ne_zero⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨atan2_supported_complex, fun E hE =>
    rule7_holdsF (PowerCalc.complexWith E) (PhaseCalc.complex hE) (ScaledPow.complex E)
      two_ne_zero⟩

end

end OSR.Rubi.S4_1_5
