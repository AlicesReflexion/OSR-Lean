module

public import OSR.Rubi.C4.S4_1_0_3.Stated
public import OSR.Toolkit.AddedTerm
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.1.0.3 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S4_1_0_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule14` with a change: only points x are taken where neither a cos(e + f x) nor b sin(e + f x)
is a real number ≤ 0 (`offCutComplex`). Without it: over ℂ the printed result is not continuous
across the cut of the square roots of a cos(e + f x) and b sin(e + f x), although the integrand is
differentiable there. -/
def rule14_offCut : CRule := {rule14 with
  id := rule14.id ++ "_off_cut"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]}

/-- The heads `rule14_offCut` uses, with their registered meanings. -/
def rule14_offCut.heads : List OSR.HeadSem := []

theorem rule14_offCut_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14_offCut.conditions
      (.app2 .add (.app2 .mul (.int 0) (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (-1)))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))) rule14_offCut.body)
      rule14_offCut.result rule14_offCut.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule14_offCut)) rfl (by decide) fun env hc x hF _ => ?_
  simp only [rule14_offCut, rule14, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := a * (I.cos (e + f * x))⁻¹) (e := m + -1 * 1) (r := P.pow (a * (I.cos (e + f * x))⁻¹) m * (a * (I.cos (e + f * x))⁻¹)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := b * (I.sin (e + f * x))⁻¹) (e := n + 1) (r := P.pow (b * (I.sin (e + f * x))⁻¹) n * (b * (I.sin (e + f * x))⁻¹)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a * I.cos (e + f * x)) (e := m + -1 * 1) (r := P.pow (a * I.cos (e + f * x)) (m + -1)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a * (I.cos (e + f * x))⁻¹) (e := m + -1 * 1 + -1) (r := P.pow (a * (I.cos (e + f * x))⁻¹) m * ((a * (I.cos (e + f * x))⁻¹) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := b * (I.sin (e + f * x))⁻¹) (e := n + 1 + -1) (r := P.pow (b * (I.sin (e + f * x))⁻¹) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := a * I.cos (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow (a * I.cos (e + f * x)) (m + -1) * (a * I.cos (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := b * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (b * I.sin (e + f * x)) (n + 1) * (b * I.sin (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.shift (v := a * I.cos (e + f * x)) (e := -1 * m) (r := (P.pow (a * I.cos (e + f * x)) (m + -1))⁻¹ * (a * I.cos (e + f * x))⁻¹) (-1) (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.shift (v := b * I.sin (e + f * x)) (e := -1 * n) (r := (P.pow (b * I.sin (e + f * x)) (n + 1))⁻¹ * (b * I.sin (e + f * x))) (-1) 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, and_true]
  refine ⟨⟨hp8.1, hp9.1⟩, ⟨⟨⟨⟨⟨pow_ne_zero _ (H4), H8, hp1.1⟩, H10, hp2.1⟩, hp3.1⟩, H7⟩, fun _ => FnDeriv.sec L.fn H8 rfl, fun _ => FnDeriv.csc L.fn H10 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (a * I.cos (e + f * x)) (m + -1) ≠ 0 := (L.pow_ne H6)
  have hx2 : P.pow (b * I.sin (e + f * x)) (n + 1) ≠ 0 := (L.pow_ne H7)
  have hx3 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H8)
  have hx4 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H10)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a * X1⁻¹) m = X3 at *
  generalize P.pow (b * X2⁻¹) n = X4 at *
  generalize P.pow (a * X1) (m + -1) = X5 at *
  generalize P.pow (b * X2) (n + 1) = X6 at *
  field_simp
  ring

theorem rule14_offCut_v2fractional_complex : CRule.HoldsFX rule14_offCut.heads rule14_offCut .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule14_offCut.heads])
    (fun E _ => by
      change CutThin _ _ "x" rule14_offCut.conditions rule14_offCut.body _
      refine cutThin_of_varies fun env hcs t _ e he => ?_
      have ha := ne_of_condF hcs "a" (by simp [rule14_offCut])
      have hb := ne_of_condF hcs "b" (by simp [rule14_offCut])
      have hf := ne_of_condF hcs "f" (by simp [rule14_offCut])
      rcases List.mem_pair.1 he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedF],
          (varies_mul_cos (e := env "e") ha hf).congr fun v => by simp [evalF]; exact .inl rfl⟩
      · exact ⟨.of_forall fun v => by simp [DefinedF],
          (varies_mul_sin (e := env "e") hb hf).congr fun v => by simp [evalF]; exact .inl rfl⟩)
    fun E _ env hc t hF he => by
      have h1 := AntiderivRecHoldsF.of_added (rule14_offCut_reduction (.offLog E)) hc hF (he.mono fun v hv => by
        exact ⟨⟨by simp [DefinedF], by simp [DefinedF], .inr (.inl (hv _ (by simp [rule14_offCut])))⟩,
          by simp [DefinedF], by simp [DefinedF], .inr (.inl (hv _ (by simp [rule14_offCut])))⟩)
      exact h1

end

end OSR.Rubi.S4_1_0_3
