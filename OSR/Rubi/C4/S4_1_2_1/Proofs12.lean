module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.1.2.1 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S4_1_2_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule93_listRule90` with a change: the zeros of a² - b² sin²(e + f x) are left out (`excluded`).
Without it: the integrand has a finite value at the zeros of a² - b² sin²(e + f x), but the result
or a new integrand divides by 0 there. -/
def rule93_listRule90_excluded : CRule := {rule93_listRule90 with
  id := rule93_listRule90.id ++ "_excluded"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))]}

/-- The heads `rule93_listRule90_excluded` uses, with their registered meanings. -/
def rule93_listRule90_excluded.heads : List OSR.HeadSem := []

theorem rule93_listRule90_excluded_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule93_listRule90_excluded.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1)))) rule93_listRule90_excluded.body)
      rule93_listRule90_excluded.result rule93_listRule90_excluded.integrals := by
  refine L.reduction (derivative% rule93_listRule90_excluded) rfl (by decide) fun env hc x hF => ?_
  simp only [rule93_listRule90_excluded, rule93_listRule90, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (d * I.sin (e + f * x)) n * (d * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H8, H7⟩, hp1.1, H7⟩, H2, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 * X1 ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule93_listRule90_excluded_isolated [CharZero 𝕜] (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule93_listRule90_excluded.conditions rule93_listRule90_excluded.body [(.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have hb : env "b" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hc (.ne (.var "b") (.int 0)) (by simp [rule93_listRule90_excluded, rule93_listRule90])
  have hf : env "f" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hc (.ne (.var "f") (.int 0)) (by simp [rule93_listRule90_excluded, rule93_listRule90])
  filter_upwards [L.fn.sine_sum_isolated (env "a") (env "e") hb hf t,
    L.fn.sine_sum_isolated (env "a") (env "e") (neg_ne_zero.2 hb) hf t] with v h1 h2
  have hv : env "a" ^ 2 + -1 * env "b" ^ 2 * I.sin (env "e" + env "f" * v) ^ 2 ≠ 0 := fun h =>
    mul_ne_zero h1 h2 (by linear_combination h)
  exact ⟨(L.read _ _).2.2 (by simp [Dom]), by
    rw [(L.read _ _).1]
    simpa [val] using hv⟩

theorem rule93_listRule90_excluded_v2fractional_real : CRule.HoldsFX rule93_listRule90_excluded.heads rule93_listRule90_excluded .real :=
  ⟨by simp [Supported, rule93_listRule90_excluded.heads], fun E _ => ⟨rule93_listRule90_excluded_isolated (Laws.realWith E),
    ((rule93_listRule90_excluded_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule93_listRule90_excluded_v2fractional_complex : CRule.HoldsFX rule93_listRule90_excluded.heads rule93_listRule90_excluded .complex :=
  ⟨by simp [Supported, rule93_listRule90_excluded.heads], fun E _ => ⟨rule93_listRule90_excluded_isolated (Laws.complexWith E),
    ((rule93_listRule90_excluded_reduction (Laws.complexWith E)).away_one _)⟩⟩

end

end OSR.Rubi.S4_1_2_1
