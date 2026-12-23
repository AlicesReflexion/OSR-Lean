module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_7

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.7 #23: rewriting as the same integral. -/
theorem rubi417r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule56.conditions
      rule56.body rule56.result
      rule56.integrals := by
  intro env _ t hF
  simp [rule56, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule56_fractional_real : rule56.HoldsF .real :=
  rubi417r23_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule56_fractional_complex : rule56.HoldsF .complex :=
  rubi417r23_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.7 #26: rewriting as the same integral. -/
theorem rubi417r26_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule63.conditions
      rule63.body rule63.result
      rule63.integrals := by
  intro env _ t hF
  simp [rule63, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule63_fractional_real : rule63.HoldsF .real :=
  rubi417r26_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule63_fractional_complex : rule63.HoldsF .complex :=
  rubi417r26_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.7 #28: rewriting as the same integral. -/
theorem rubi417r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule70.conditions
      rule70.body rule70.result
      rule70.integrals := by
  intro env _ t hF
  simp [rule70, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule70_fractional_real : rule70.HoldsF .real :=
  rubi417r28_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule70_fractional_complex : rule70.HoldsF .complex :=
  rubi417r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.1.7 #24: `cos^m = (1 - sin²)^(m/2)` for `m/2` a positive integer. -/
theorem rule60_fractional_real : rule60.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule60.conditions
    rule60.body rule60.result
      rule60.integrals
  intro env hcs t hF
  simp [rule60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, S4_1.sin_r, S4_1.cos_r] at *
  obtain ⟨⟨k, hk⟩, -, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  obtain rfl : m = 2 * (k : ℝ) := by linarith
  obtain ⟨hC, hS, hA⟩ := hF
  refine ⟨⟨hC.mono fun x h => Or.inl (by
    rw [S4_1.one_sub_sin]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (Toolkit.base_ne_zero_of_powDefined h)))), hS, hA⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  rw [S4_1.one_sub_sin, S4.pow_two_mul, show 2 * (k : ℝ) * 2⁻¹ = k by ring]

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule76_nondegenerate : CRule := { rule76 with
  id := rule76.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)), .ne (.var "a") (.int 0)] }

theorem rule76_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule76_nondegenerate.conditions rule76_nondegenerate.body
        rule76_nondegenerate.result rule76_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule76_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule76_nondegenerate, rule76, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "d" = d,
      env "p" = p at *
  obtain ⟨Ho1, H1⟩ := hc
  have hn1 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (H1)
  have hc1 : PowerIs P (1 / a) p _ := Mo.const Ho1 (1 / a) hn1 (by
      first | ring1 | (field_simp <;> ring)) L.pow H1
  have hn2 : a + b * c ^ 2 * I.sin (e + f * x) ^ 2 + 2 * b * c * I.cos (e + f * x) * d * I.sin
      (e + f * x) + b * I.cos (e + f * x) ^ 2 * d ^ 2 ≠ 0 := fun h => (L.pow.ne_zero _ _ hF)
      (by linear_combination h)
  have hn3 : a + b * c ^ 2 * I.sin (e + f * x) ^ 2 + 2 * b * c * I.cos (e + f * x) * d * I.sin
      (e + f * x) + b * I.cos (e + f * x) ^ 2 * d ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hm1 : PowerIs P (1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹) p (P.pow
      (a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2) p * P.pow (1 / a) p) := (Mo.mul
      (PowerIs.of hF) hc1).congr (by
      have hz0 : a ≠ 0 := H1; have hz1 : a + b * c ^ 2 * I.sin (e + f * x) ^ 2 + 2 * b * c * I.cos
        (e + f * x) * d * I.sin (e + f * x) + b * I.cos (e + f * x) ^ 2 * d ^ 2 ≠ 0 :=
        hn3; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := 1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹)
      (e := p) (r := P.pow (a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2) p * P.pow
      (1 / a) p) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2) (e :=
      p + -1) (r := P.pow (a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2) p *
      (a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := 1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹)
      (e := p + -1) (r := P.pow (a + b * (c * I.sin (e + f * x) + d * I.cos
      (e + f * x)) ^ 2) p * P.pow (1 / a) p * (1 + b * (c * I.sin (e + f * x) + d * I.cos
      (e + f * x)) ^ 2 * a⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨H1, hp1.1⟩, ⟨hF, ⟨H1, hp1.1⟩, mul_ne_zero ((L.pow_ne hF)) ((L.pow_ne hc1.1))⟩,
      fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / a) p _ := Mo.const Ho1 (1 / a) hn1 (by
      first | ring1 | (field_simp <;> ring)) L.pow H1
  have hm2 : PowerIs P (1 / a) p (P.pow (1 / a) p) := hc2.congr (by
      have hz0 : a ≠ 0 := H1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := 1 / a) (e := p) (r := P.pow (1 / a) p) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / a) p ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2) p ≠ 0 :=
      (L.pow_ne hF)
  have hx3 : a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 ≠ 0 :=
      (L.pow.ne_zero _ _ hF)
  have hn4 : 1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹ ≠ 0 := by
    rw [show 1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹ =
        ((a + b * c ^ 2 * I.sin (e + f * x) ^ 2 + 2 * b * c * I.cos (e + f * x) * d * I.sin
        (e + f * x) + b * I.cos (e + f * x) ^ 2 * d ^ 2)) / (a) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (hn2) (H1)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (a + b * (c * X1 + d * X2) ^ 2) p = X3 at *
  generalize P.pow (1 / a) p = X4 at *
  generalize eD1 : a + b * (c * X1 + d * X2) ^ 2 = D1 at *
  generalize eD2 : 1 + b * (c * X1 + d * X2) ^ 2 * a⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule76_nondegenerate_fractional_real : rule76_nondegenerate.HoldsF .real :=
    rule76_nondegenerate_reduction Laws.real .real

end

end OSR.Rubi.S4_1_7
