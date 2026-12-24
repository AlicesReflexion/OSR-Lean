module

public import OSR.Rubi.C4.S4_3_2_1.Stated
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

/-! Variants of rules in section 4.3.2.1 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S4_3_2_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule38` with a change: the conditions f ≠ 0 and m ≠ 0; the tests that 2 m is an integer and m <
0 are not needed. Without it: the result divides by 2 a f m, so it has no value where that is 0,
although the integrand has one. -/
def rule38_nondegenerate : CRule := {rule38 with
  id := rule38.id ++ "_nondegenerate"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0), .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0)]}

theorem rule38_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule38_nondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))) rule38_nondegenerate.body)
      rule38_nondegenerate.result rule38_nondegenerate.integrals := by
  refine L.reduction (derivative% rule38_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule38_nondegenerate, rule38, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨H1, hq1, H2, H3, H4⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨H9, hp2.1⟩, H9⟩, ⟨H9, H10⟩, (L.root_ne H10 H6)⟩, ⟨⟨⟨⟨⟨H9, H8⟩, H9, H10⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (H4)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (hv1))) (H4)⟩, fun _ => FnDeriv.tan L.fn H9 rfl, fun _ => FnDeriv.tan L.fn H9 rfl, fun _ => H6⟩, ?_⟩
  have hs1 := L.root_sq _ H10
  refine eq_of_relation ((-(P.pow (a + b * I.tan (e + f * x)) m * (4 * a ^ 2 * c * m + 4 * a ^ 2 * d * m * I.tan (e + f * x) + 4 * a * b * c * m * I.tan (e + f * x) + 4 * a * b * d * m * I.tan (e + f * x) ^ 2 + a * b * d * I.tan (e + f * x) ^ 2 + a * b * d + 2 * b ^ 2 * c * m * I.tan (e + f * x) ^ 2 + 2 * b ^ 2 * c * m + 2 * b ^ 2 * d * m * I.tan (e + f * x) ^ 3 + 2 * b ^ 2 * d * m * I.tan (e + f * x) + b ^ 2 * d * I.tan (e + f * x) ^ 3 + b ^ 2 * d * I.tan (e + f * x)))) / (4 * a * m * I.root (c + d * I.tan (e + f * x)) 2 * (a + b * I.tan (e + f * x)) * (c + d * I.tan (e + f * x)))) hs1 ?_
  refine eq_of_relation ((-(P.pow (a + b * I.tan (e + f * x)) m * (2 * a * c * m + 2 * a * d * m * I.tan (e + f * x) - a * d * I.tan (e + f * x) - b * d * I.tan (e + f * x) ^ 2))) / (4 * m * I.root (c + d * I.tan (e + f * x)) 2 * a ^ 2 * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : I.root (c + d * I.tan (e + f * x)) 2 ≠ 0 := (L.root_ne H10 H6)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule38_nondegenerate_holds [CharZero 𝕜] [CompleteSpace 𝕜] (L : Laws I P)
    (E : RootEdge I) (S : ∀ u, HasStrictDerivAt I.sin (I.cos u) u)
    (C : ∀ u, HasStrictDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHoldsF I P "x" rule38_nondegenerate.conditions rule38_nondegenerate.body
      rule38_nondegenerate.result rule38_nondegenerate.integrals := by
  refine AntiderivRecHoldsF.of_added_near (rule38_nondegenerate_reduction L) fun env hcs t hF => ?_
  have hc : env "c" ^ 2 + env "d" ^ 2 ≠ 0 := by
    have := (L.cond env _).1 (hcs (.ne (.app2 .add (.pow (.var "c") (.int 2))
      (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rule38_nondegenerate]))
    simpa [CondVal, val, Dom] using this
  have hf := ne_of_condF hcs "f" (by simp [rule38_nondegenerate])
  have hF' := hF.mono fun v hv => (L.read _ _).2.1 hv
  simp [rule38_nondegenerate, rule38, Dom, val] at hF'
  have hT : ∀ᶠ v in 𝓝 t, I.tanDefined (env "e" + env "f" * v) ∧
      I.rootDefined (env "c" + env "d" * I.tan (env "e" + env "f" * v)) 2 :=
    hF'.1.1.and hF'.2.2
  have hv := tangent_sum_ne_zero E L.fn S C hf hc (L.fn.tan_ne _ hT.self_of_nhds.1)
    (hT.mono fun v hv => hv.2)
  refine (L.read _ _).2.2 ?_
  simp [Dom, val]
  exact ⟨hT.self_of_nhds.1, hv⟩

/-- Over ℝ, a² + b² = 0 gives a = b = 0, which contradicts b c ≠ a d. -/
theorem rule38_nondegenerate_no_real_instance : rule38_nondegenerate.NoRealInstance [] :=
  CRule.noRealInstance_sumSq_det "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rule38_nondegenerate_fractional_complex : rule38_nondegenerate.HoldsF .complex :=
  rule38_nondegenerate_holds Laws.complex .complex Complex.hasStrictDerivAt_sin
    Complex.hasStrictDerivAt_cos

end

end OSR.Rubi.S4_3_2_1
