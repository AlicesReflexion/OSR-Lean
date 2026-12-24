module

public import OSR.Rubi.C1.S1_2_1_4.Stated6
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_2_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule11_complexCoefficients.conditions rule11_complexCoefficients.body rule11_complexCoefficients.result rule11_complexCoefficients.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule11_complexCoefficients, Conds, CondVal, Values, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hv hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f,
      env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -, -, hc0, -, -, -, -⟩ := hc
  have Hr : I.rootDefined (-1 * a * c) 2 := by tauto
  obtain ⟨h1, h2⟩ := hF
  have h3 := Hr
  have h4 := L.root_sq _ h3
  have h5 := L.pow.ne_zero _ _ h1
  generalize I.root (-1 * a * c) 2 = s at *
  have e1 : (-1 * s + c * x) * (s + c * x) = c * (a + c * x ^ 2) := by linear_combination -h4
  have h6 := e1 ▸ mul_ne_zero hc0 h5
  obtain ⟨h7, h8⟩ := mul_ne_zero_iff.1 h6
  have p1 := L.int_pow (e := (k : 𝕜)) k h7 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h8 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k hc0 rfl rfl
  have p4 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have h9 := zpow_ne_zero k hc0
  rw [p1.2, p2.2, p3.2, p4.2, ← mul_zpow, e1, mul_zpow]
  refine ⟨⟨⟨⟨h3, p1.1⟩, h3, p2.1⟩, h2⟩, ⟨p3.1, h9⟩, ?_⟩
  generalize c ^ k = C at *
  field_simp

theorem rule11_complexCoefficients_v2fractional_real : CRule.HoldsFX rule11_complexCoefficients.heads rule11_complexCoefficients .real :=
  ⟨by simp [Supported, rule11_complexCoefficients.heads],
    fun E _ => rule11_complexCoefficients_linear (NearLaws.realWith E)⟩

theorem rule11_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule11_complexCoefficients.heads rule11_complexCoefficients .complex :=
  ⟨by simp [Supported, rule11_complexCoefficients.heads],
    fun E _ => rule11_complexCoefficients_linear (NearLaws.complexWith E)⟩

end OSR.Rubi.S1_2_1_4
