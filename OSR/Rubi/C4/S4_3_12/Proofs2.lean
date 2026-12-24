module

public import OSR.Rubi.C4.S4_3_12.Stated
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

/-! Variants of rules in section 4.3.12 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S4_3_12

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule6_source` with a change: only points x are taken where sin(a + b x + c x²) is not a real
number ≤ 0 (`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut
of ln(sin(a + b x + c x²)), although the integrand is differentiable there. -/
def rule6_source_offCut : CRule := {rule6_source with
  id := rule6_source.id ++ "_off_cut"
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)]
  offCutComplex := [(.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]}

/-- The heads `rule6_source_offCut` uses, with their registered meanings. -/
def rule6_source_offCut.heads : List OSR.HeadSem := []

theorem rule6_source_offCut_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule6_source_offCut.conditions
      (.app2 .add (.app2 .mul (.int 0) (.app1 .ln (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))) rule6_source_offCut.body)
      rule6_source_offCut.result rule6_source_offCut.integrals := by
  refine L.reduction (derivative% rule6_source_offCut) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6_source_offCut, rule6_source, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  refine ⟨H6, ⟨⟨⟨H5, mul_ne_zero (by norm_num) (H4)⟩, mul_ne_zero (by norm_num) (H4)⟩, fun _ => FnDeriv.ln lc H5 rfl⟩, ?_⟩
  refine eq_of_relation ((-(e * (b + 2 * c * x))) / (2 * c)) (L.fn.cot_eq (a + b * x + c * x ^ 2)) ?_
  have hx1 : I.sin (a + b * x + c * x ^ 2) ≠ 0 := (lc.ln_ne _ H5)
  generalize I.sin (a + b * x + c * x ^ 2) = X1 at *
  generalize I.ln X1 = X2 at *
  generalize I.fn .cot (a + b * x + c * x ^ 2) = X3 at *
  generalize I.cos (a + b * x + c * x ^ 2) = X4 at *
  field_simp
  ring

theorem rule6_source_offCut_v2fractional_complex : CRule.HoldsFX rule6_source_offCut.heads rule6_source_offCut .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule6_source_offCut.heads])
    (fun E _ => by
      change CutThin _ _ "x" rule6_source_offCut.conditions rule6_source_offCut.body _
      refine cutThin_of_varies fun env hcs t _ e he => ?_
      have hc := ne_of_condF hcs "c" (by simp [rule6_source_offCut])
      obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun v => ⟨⟨trivial, trivial, trivial⟩, trivial, defined_sq _ trivial⟩,
        (varies_sin_quadratic (a := env "a") (b := env "b") hc).congr fun v => by
          simp [evalF, (PowerCalc.complexWith E).pow_two]; rfl⟩)
    fun E _ env hc t hF he => by
      have h1 := AntiderivRecHoldsF.of_added (rule6_source_offCut_reduction (.offLog E) (LogCalc.offLog E)) hc hF (he.mono fun v hv => by
        exact ⟨⟨⟨trivial, trivial, trivial⟩, trivial, defined_sq _ trivial⟩,
          hv _ (List.mem_singleton.2 rfl)⟩)
      exact h1

end

end OSR.Rubi.S4_3_12
