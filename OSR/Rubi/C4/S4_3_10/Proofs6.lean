module

public import OSR.Rubi.C4.S4_3_10.Stated
public import OSR.Toolkit.AddedTerm
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.NoInstance
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.3.10 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S4_3_10

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule12_source` with a change: only points x are taken where c + d x is not a real number ≤ 0
(`offCutComplex`), and the condition d ≠ 0 is added, since the result divides by d. Without it: over
ℂ the printed result is not continuous across the cut of ln(c + d x), although the integrand is
differentiable there. -/
def rule12_source_offCut : CRule := {rule12_source with
  id := rule12_source.id ++ "_off_cut"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0), .ne (.var "d") (.int 0)]
  offCutComplex := [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))]}

/-- The heads `rule12_source_offCut` uses, with their registered meanings. -/
def rule12_source_offCut.heads : List OSR.HeadSem := []

theorem rule12_source_offCut_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule12_source_offCut.conditions
      (.app2 .add (.app2 .mul (.int 0) (.app1 .ln (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x"))))) rule12_source_offCut.body)
      rule12_source_offCut.result rule12_source_offCut.integrals := by
  refine L.reduction (derivative% rule12_source_offCut) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12_source_offCut, rule12_source, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hab, hd⟩ := hc
  have hu : c + d * x ≠ 0 := left_ne_zero_of_mul hF.2.2
  have hv : a + b * I.tan (e + f * x) ≠ 0 := right_ne_zero_of_mul hF.2.2
  have ha : a ≠ 0 := fun h => hv (by
    have hb : b = 0 := (pow_eq_zero_iff two_ne_zero).1 (by rw [h] at hab; linear_combination hab)
    rw [h, hb]
    ring)
  have hb : b ≠ 0 := fun h => ha ((pow_eq_zero_iff two_ne_zero).1 (by
    rw [h] at hab
    linear_combination hab))
  have ht : I.tanDefined (e + f * x) := by tauto
  have hC := L.fn.tan_ne _ ht
  obtain ⟨c2, s2⟩ := L.fn.double (2 * e + 2 * f * x) (e + f * x) (by ring)
  have sq := L.fn.sq (e + f * x)
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have n1 := mul_ne_zero (mul_ne_zero h2 ha) hd
  have n2 := mul_ne_zero h2 ha
  have n3 := mul_ne_zero h2 hb
  refine ⟨by tauto, ⟨by tauto, fun _ => FnDeriv.ln lc hF.1 rfl⟩, ?_⟩
  rw [c2, s2]
  rw [L.fn.tan_eq] at hv ⊢
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  generalize c + d * x = U at *
  have hw : a * C + b * S ≠ 0 := fun h => hv (by field_simp; linear_combination h)
  have e1 : a + b * (S * C⁻¹) = (a * C + b * S) * C⁻¹ := by field_simp
  rw [e1, mul_inv U, mul_inv (a * C + b * S), inv_inv]
  have i1 : 2 * a * (2 * a)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero h2 ha)
  have i2 : 2 * b * (2 * b)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero h2 hb)
  have i3 : (2 * a)⁻¹ * b + (2 * b)⁻¹ * a = 0 := by
    field_simp
    linear_combination hab
  have i4 : d * (2 * a * d)⁻¹ = (2 * a)⁻¹ := by field_simp
  have key : (2 * a)⁻¹ + (2 * a)⁻¹ * (1 - 2 * S ^ 2) + (2 * b)⁻¹ * (2 * S * C) =
      C * (a * C + b * S)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hw]
    generalize (2 * a)⁻¹ = A at *
    generalize (2 * b)⁻¹ = B at *
    linear_combination (C - 2 * A * (a * C + b * S)) * sq + C ^ 3 * i1 + S ^ 2 * C * i2 +
      2 * S * C ^ 2 * i3
  generalize (a * C + b * S)⁻¹ = W at *
  linear_combination U⁻¹ * key + U⁻¹ * i4

/-- Over ℝ, a² + b² = 0 gives a = b = 0, and then the integrand divides by 0. -/
theorem rule12_source_offCut_no_real_instance : rule12_source_offCut.NoRealInstance [] := by
  refine CRule.noRealInstance_at fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := sumSq_iff.1 (hc (sumSq "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule12_source_offCut, rule12_source, CondF, DefinedF, evalF, ↓evalF_two,
    ↓evalF_four, ↓evalF_neg_one, ↓definedF_two, ↓definedF_four, ↓definedF_neg_one] at hv
  simp [intValue?_eq, Interp.real, Interp.withExt, h1, h2] at hv

theorem rule12_source_offCut_v2fractional_complex :
    CRule.HoldsFX rule12_source_offCut.heads rule12_source_offCut .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule12_source_offCut.heads])
    (fun _ _ => cutThin_of_moves (by decide)) fun E _ env hc t hF he =>
      AntiderivRecHoldsF.of_added (rule12_source_offCut_reduction (.offLog E) (LogCalc.offLog E)) hc hF (he.mono fun v hv => by
        exact ⟨by simp [DefinedF], hv _ (by simp [rule12_source_offCut])⟩)

end

end OSR.Rubi.S4_3_10
