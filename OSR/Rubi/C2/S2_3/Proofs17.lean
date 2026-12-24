module

public import OSR.Rubi.C2.S2_3.Stated9
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule95_complexCoefficients_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule95_complexCoefficients.conditions rule95_complexCoefficients.body rule95_complexCoefficients.result rule95_complexCoefficients.integrals := by
  refine L.reduction_exp (derivative% rule95_complexCoefficients) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule95_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Smooth,
    ExpSmooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "F" = F, env "e" = e, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := P.pow F (e * (c + d * x))) (e := n + -1) (r := P.pow (P.pow F (e
      * (c + d * x))) n * (P.pow F (e * (c + d * x)))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : d * e ≠ 0 := by
    rw [show d * e = d * e by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (c * e) (d * e) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1.1) (Or.inl hn1)
  refine ⟨⟨⟨H7, H8⟩, ⟨H7, H8⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, hb1⟩,
      ⟨fun _ => FnDeriv.ln lc H9 rfl, fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : P.pow F (e * (c + d * x)) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : a + b * P.pow (P.pow F (e * (c + d * x))) n ≠ 0 := (lc.ln_ne _ H9)
  generalize P.pow F (e * (c + d * x)) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize I.ln (a + b * X2) = X3 at *
  generalize I.ln F = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule95_complexCoefficients_v2fractional_real : CRule.HoldsFX rule95_complexCoefficients.heads rule95_complexCoefficients .real :=
  ⟨by simp [Supported, rule95_complexCoefficients.heads], fun E _ =>
    rule95_complexCoefficients_reduction (Laws.realWith E) (LogCalc.realWith E) (ExpBase.real E)⟩

theorem rule95_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule95_complexCoefficients.heads rule95_complexCoefficients .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule95_complexCoefficients.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule95_complexCoefficients_reduction (Laws.offLog E) (LogCalc.offLog E) (ExpBase.offLog E)

end OSR.Rubi.S2_3
