module

public import OSR.HeadSemantics
public import OSR.Rubi.C4.S4_1_2_1.Stated6
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.LinearCombinationHalves
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LinearCombinationPowerFactor

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi.S4_1_2_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The factor `√(b/|b| sin) / √(d sin)`, with the value `1/√(d |b|/b)` wherever it is defined. -/
def rule84_factor : Expr :=
  (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "b"))
    (.int (-1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int
    2)) (.pow (.app2 .root (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul
    (.var "f") (.var "x"))))) (.int 2)) (.int (-1))))

/-- The integral of the result. -/
def rule84_integrand : Expr :=
  (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var
    "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))
    (.app2 .root (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .abs (.var "b")) (.int (-1))))
    (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.int
    (-1))))

theorem rule84_values [CharZero 𝕜] (L : NearLaws I P)
    (hA : ∀ b : 𝕜, b ≠ 0 → I.fnDefined .abs b ∧ I.lt 0 (I.fn .abs b)) {env : String → 𝕜}
    (hc : Conds I P env rule84.conditions) {x : 𝕜}
    (hF : Dom I P (Function.update env "x" x) rule84.body) :
    Dom I P (Function.update env "x" x) rule84_integrand ∧
      Dom I P (Function.update env "x" x) rule84_factor ∧
      val I P (Function.update env "x" x) rule84_factor =
        (I.root (env "d" * (env "b")⁻¹ * I.fn .abs (env "b")) 2)⁻¹ ∧
      val I P (Function.update env "x" x) rule84_factor *
        val I P (Function.update env "x" x) rule84_integrand =
          val I P (Function.update env "x" x) rule84.body := by
  simp only [rule84, rule84_factor, rule84_integrand, Conds, CondVal, CondF, Doms, Dom, val,
    withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hd : I.lt 0 (env "d" * (env "b")⁻¹) := by tauto
  have hb : env "b" ≠ 0 := fun h => (L.root_of_pos _ hd).2 (by simp [h])
  obtain ⟨hA1, hA2⟩ := hA _ hb
  have hA3 := (L.root_of_pos _ hA2).2
  have hr : I.rootDefined (env "d" * I.sin (env "e" + env "f" * x)) 2 := by tauto
  have h0 : I.root (env "a" + env "b" * I.sin (env "e" + env "f" * x)) 2 ≠ 0 ∧
      I.root (env "d" * I.sin (env "e" + env "f" * x)) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have e : env "d" * I.sin (env "e" + env "f" * x) = env "d" * (env "b")⁻¹ * I.fn .abs (env "b") *
      (env "b" * (I.fn .abs (env "b"))⁻¹ * I.sin (env "e" + env "f" * x)) := by field_simp
  obtain ⟨t1, t2⟩ := L.root_scale _ _ (L.lt_mul _ _ hd hA2) (e ▸ hr)
  rw [← e] at t2
  have t3 := right_ne_zero_of_mul (t2 ▸ h0.2)
  have t4 := left_ne_zero_of_mul (t2 ▸ h0.2)
  refine ⟨?_, by tauto, ?_, ?_⟩
  · simp only [mul_eq_zero, not_or]
    tauto
  · rw [t2]
    generalize I.root (env "b" * (I.fn .abs (env "b"))⁻¹ * I.sin (env "e" + env "f" * x)) 2 = u at *
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ t3, mul_one]
  · obtain ⟨h1, h2⟩ := h0
    generalize I.root (env "b" * (I.fn .abs (env "b"))⁻¹ * I.sin (env "e" + env "f" * x)) 2 = u at *
    generalize I.root (env "d" * I.sin (env "e" + env "f" * x)) 2 = v at *
    generalize I.root (env "a" + env "b" * I.sin (env "e" + env "f" * x)) 2 = w at *
    field_simp

theorem rule84_linear [CharZero 𝕜] (L : NearLaws I P)
    (hA : ∀ b : 𝕜, b ≠ 0 → I.fnDefined .abs b ∧ I.lt 0 (I.fn .abs b)) :
    AntiderivRecHoldsF I P "x" rule84.conditions rule84.body rule84.result rule84.integrals :=
  L.reduction_const (n := "I1") (C := rule84_factor) (H := rule84_integrand) ⟨by decide, by decide⟩
    (fun _ hc _ hF =>
      have h := rule84_values L hA hc hF
      ⟨⟨h.1, trivial⟩, h.2.1, h.2.2.2⟩)
    fun _ hc _ _ hx hy =>
      (rule84_values L hA hc hx).2.2.1.trans (rule84_values L hA hc hy).2.2.1.symm

theorem rule84_v2fractional_real : CRule.HoldsFX rule84.heads rule84 .real :=
  ⟨by simp [Supported, rule84.heads], fun E _ =>
    rule84_linear (NearLaws.realWith E) fun _ h => ⟨trivial, abs_pos.2 h⟩⟩

theorem rule84_v2fractional_complex : CRule.HoldsFX rule84.heads rule84 .complex :=
  ⟨by simp [Supported, rule84.heads], fun E _ =>
    rule84_linear (NearLaws.complexWith E) fun _ h => ⟨trivial, rfl, rfl, norm_pos_iff.2 h⟩⟩

end

end OSR.Rubi.S4_1_2_1
