module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_6

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule53_source_real : rule53_source.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand Interp.real
  intro env guards w hw
  have g := guards _ (show rule53_source.conditions[0]! ∈ rule53_source.conditions by simp [rule53_source])
  normalise [rule53_source,Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨n, hn⟩ := g
  normalise [rule53_source,Defined,eval,Interp.real, hn, Fn.csc, Fn.sec, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let u := Real.sin (env "d" + env "e" * w)
  let v := Real.cos (env "d" + env "e" * w)
  have hu : u ≠ 0 := hw.2.1
  have factor : b + a*u + c*v = u*(a + b*u⁻¹ + c*(v/u)) := by field_simp; ring
  change (n < 0 → b+a*u+c*v ≠ 0) ∧ u^n*(a+b*u⁻¹+c*(v/u))^n = (b+a*u+c*v)^n
  rw [factor, mul_zpow]
  exact ⟨fun h => mul_ne_zero hu (hw.2.2 h), rfl⟩

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule54_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule54)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule54, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
  have hx1 : I.cos (d + e * x) ≠ 0 := (L.fn.sec_ne _ H2)
  have hn1 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H4) (by
    rw [show a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
        (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) * (1 / I.cos (d + e * x)) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hm1 : PowerIs P (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) n (P.pow (I.cos
      (d + e * x)) n * P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) n) := (Mo.mul (PowerIs.of H1) (PowerIs.of H4)).congr
      (by
      have hz0 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := hn2; have hz1 : I.cos
        (d + e * x) ≠ 0 := (L.fn.sec_ne _ H2); first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := n) (r := P.pow
      (I.cos (d + e * x)) n * P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) *
      (I.cos (d + e * x))⁻¹)) n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (d + e * x)) (e := n + -1) (r := P.pow (I.cos (d + e * x)) n *
      (I.cos (d + e * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (e := n + -1) (r := P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹)) n * (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := n + -1) (r :=
      P.pow (I.cos (d + e * x)) n * P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) *
      (I.cos (d + e * x))⁻¹)) n * (b + a * I.cos (d + e * x) + c * I.sin (d + e * x))⁻¹) 1
      (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨hp1.1, ⟨⟨⟨H1, ⟨H2, H3⟩, H4⟩, hp1.1, mul_ne_zero ((L.pow_ne H1)) ((L.pow_ne H4))⟩,
      fun _ => FnDeriv.sec L.fn H2 rfl, fun _ => FnDeriv.tan L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) n ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (I.cos (d + e * x)) n ≠ 0 := (L.pow_ne H1)
  have hx4 : a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) ≠ 0 :=
      (L.pow.ne_zero _ _ H4)
  have hn3 : b + a * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize P.pow (a + b * X1⁻¹ + c * (X2 * X1⁻¹)) n = X4 at *
  generalize eD1 : a + b * X1⁻¹ + c * (X2 * X1⁻¹) = D1 at *
  generalize eD2 : b + a * X1 + c * X2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule54_fractional_real : rule54.HoldsF .real := rule54_reduction Laws.real .real

theorem rule55_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule55)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule55, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.csc_ne _ H2)
  have hn1 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H4) (by
    rw [show a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
        (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) * (1 / I.sin (d + e * x)) by
        (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hm1 : PowerIs P (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) n (P.pow (I.sin
      (d + e * x)) n * P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) n) := (Mo.mul (PowerIs.of H1) (PowerIs.of H4)).congr
      (by
      have hz0 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := hn2; have hz1 : I.sin
        (d + e * x) ≠ 0 := (L.fn.csc_ne _ H2); first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (e := n) (r := P.pow
      (I.sin (d + e * x)) n * P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) *
      (I.sin (d + e * x))⁻¹)) n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := I.sin (d + e * x)) (e := n + -1) (r := P.pow (I.sin (d + e * x)) n *
      (I.sin (d + e * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (e := n + -1) (r := P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹)) n * (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (e := n + -1) (r :=
      P.pow (I.sin (d + e * x)) n * P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) *
      (I.sin (d + e * x))⁻¹)) n * (b + a * I.sin (d + e * x) + c * I.cos (d + e * x))⁻¹) 1
      (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨hp1.1, ⟨⟨⟨H1, ⟨H2, H3⟩, H4⟩, hp1.1, mul_ne_zero ((L.pow_ne H1)) ((L.pow_ne H4))⟩,
      fun _ => FnDeriv.csc L.fn H2 rfl, fun _ => FnDeriv.cot L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) n ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (I.sin (d + e * x)) n ≠ 0 := (L.pow_ne H1)
  have hx4 : a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) ≠ 0 :=
      (L.pow.ne_zero _ _ H4)
  have hn3 : b + a * I.sin (d + e * x) + c * I.cos (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  generalize I.sin (d + e * x) = X1 at *
  generalize I.cos (d + e * x) = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize P.pow (a + b * X1⁻¹ + c * (X2 * X1⁻¹)) n = X4 at *
  generalize eD1 : a + b * X1⁻¹ + c * (X2 * X1⁻¹) = D1 at *
  generalize eD2 : b + a * X1 + c * X2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule55_fractional_real : rule55.HoldsF .real := rule55_reduction Laws.real .real

theorem rule58_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule58)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule58, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "m" = m at *
  obtain rfl : m = -n := by linear_combination hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (e := n) (r := (P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹)) (-n))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hx1 : I.cos (d + e * x) ≠ 0 := (L.fn.sec_ne _ H1)
  have hn1 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H5) (by
    rw [show a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
        (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) * (1 / I.cos (d + e * x)) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hm1 : PowerIs P (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) n ((P.pow (I.cos
      (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (-n))⁻¹) := (Mo.mul (Mo.inv (PowerIs.of H2)) hp1).congr
      (by
      have hz0 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := hn2; have hz1 : I.cos
        (d + e * x) ≠ 0 := (L.fn.sec_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := n) (r :=
      (P.pow (I.cos (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹)) (-n))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := (I.cos (d + e * x))⁻¹) (e := n + -1) (r := P.pow (I.cos
      (d + e * x))⁻¹ n * (I.cos (d + e * x))⁻¹⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := n + -1) (r :=
      (P.pow (I.cos (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹)) (-n))⁻¹ * (b + a * I.cos (d + e * x) + c * I.sin
      (d + e * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (e := n + -1) (r := (P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹)) (-n))⁻¹ * (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin
      (d + e * x) * (I.cos (d + e * x))⁻¹))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp2.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) (inv_ne_zero ((L.pow_ne H5)))⟩, ⟨⟨⟨⟨H3,
      H2⟩, hp2.1⟩, ⟨⟨H3, H4⟩, hp1.1⟩, inv_ne_zero ((L.pow_ne H5))⟩,
      fun _ => FnDeriv.sec L.fn H3 rfl, fun _ => FnDeriv.sec L.fn H3 rfl,
      fun _ => FnDeriv.tan L.fn H4 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (I.cos (d + e * x))⁻¹ n ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (-n) ≠ 0 := (L.pow_ne H5)
  have hn3 : b + a * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hx4 : a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) ≠ 0 :=
      (L.pow.ne_zero _ _ H5)
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize P.pow X1⁻¹ n = X3 at *
  generalize P.pow (a + b * X1⁻¹ + c * (X2 * X1⁻¹)) (-n) = X4 at *
  generalize eD1 : b + a * X1 + c * X2 = D1 at *
  generalize eD2 : a + b * X1⁻¹ + c * (X2 * X1⁻¹) = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule58_fractional_real : rule58.HoldsF .real := rule58_reduction Laws.real .real

theorem rule59_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule59.conditions rule59.body rule59.result rule59.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule59)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule59, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "m" = m at *
  obtain rfl : m = -n := by linear_combination hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (e := n) (r := (P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹)) (-n))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn1 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H5) (by
    rw [show a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
        (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) * (1 / I.sin (d + e * x)) by
        (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hm1 : PowerIs P (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) n ((P.pow (I.sin
      (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (-n))⁻¹) := (Mo.mul (Mo.inv (PowerIs.of H2)) hp1).congr
      (by
      have hz0 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := hn2; have hz1 : I.sin
        (d + e * x) ≠ 0 := (L.fn.csc_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (e := n) (r :=
      (P.pow (I.sin (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹)) (-n))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := (I.sin (d + e * x))⁻¹) (e := n + -1) (r := P.pow (I.sin
      (d + e * x))⁻¹ n * (I.sin (d + e * x))⁻¹⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (e := n + -1) (r :=
      (P.pow (I.sin (d + e * x))⁻¹ n)⁻¹ * (P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹)) (-n))⁻¹ * (b + a * I.sin (d + e * x) + c * I.cos
      (d + e * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (e := n + -1) (r := (P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹)) (-n))⁻¹ * (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos
      (d + e * x) * (I.sin (d + e * x))⁻¹))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp2.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) (inv_ne_zero ((L.pow_ne H5)))⟩, ⟨⟨⟨⟨H3,
      H2⟩, hp2.1⟩, ⟨⟨H3, H4⟩, hp1.1⟩, inv_ne_zero ((L.pow_ne H5))⟩,
      fun _ => FnDeriv.csc L.fn H3 rfl, fun _ => FnDeriv.csc L.fn H3 rfl,
      fun _ => FnDeriv.cot L.fn H4 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (I.sin (d + e * x))⁻¹ n ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (-n) ≠ 0 := (L.pow_ne H5)
  have hn3 : b + a * I.sin (d + e * x) + c * I.cos (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hx4 : a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) ≠ 0 :=
      (L.pow.ne_zero _ _ H5)
  generalize I.sin (d + e * x) = X1 at *
  generalize I.cos (d + e * x) = X2 at *
  generalize P.pow X1⁻¹ n = X3 at *
  generalize P.pow (a + b * X1⁻¹ + c * (X2 * X1⁻¹)) (-n) = X4 at *
  generalize eD1 : b + a * X1 + c * X2 = D1 at *
  generalize eD2 : a + b * X1⁻¹ + c * (X2 * X1⁻¹) = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule59_fractional_real : rule59.HoldsF .real := rule59_reduction Laws.real .real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule56_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule56.conditions rule56.body rule56.result rule56.integrals := by
  refine L.reduction (derivative% rule56) rfl (by decide) fun env hc x hF => ?_
  simp only [rule56, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "m" = m at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10⟩ := hF
  have hx1 : I.cos (d + e * x) ≠ 0 := (L.fn.sec_ne _ H6)
  have hz1 : I.cos (d + e * x) ^ (-k1) = (I.cos (d + e * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.fn.sec_ne _ H6) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := (I.cos (d + e * x))⁻¹) (e := (k1 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show (I.cos (d + e * x))⁻¹ = I.cos (d + e * x) ^ (-1 : ℤ) by
          (generalize I.cos (d + e * x) = X1 at *; field_simp <;> ring), ← zpow_mul (I.cos
            (d + e * x)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn1 : a * I.cos (d + e * x) + b + c * I.sin (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H10) (by
    rw [show a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
        (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) * (1 / I.cos (d + e * x)) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz2 : (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) ^ (-k1) = ((a * I.cos
      (d + e * x) + b + c * I.sin (d + e * x)) ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos
      (d + e * x))⁻¹)) (e := -(k1 : 𝕜)) (r := ((a * I.cos (d + e * x) + b + c * I.sin
      (d + e * x)) ^ k1)⁻¹ * I.cos (d + e * x) ^ k1) (-k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (by
      rw [show a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
          (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) * I.cos (d + e * x) ^ (-1 : ℤ) by
          (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos (d + e * x)),
            show (-1 : ℤ) * (-k1) = k1 by ring, hz2])
  have hn2 : b + a * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hp3 := L.int_pow (v := b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := (k1 : 𝕜))
      (r := (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) ^ k1) k1 (hn2)
      (by push_cast; ring) (by
      rw [show b + a * I.cos (d + e * x) + c * I.sin (d + e * x) = (a * I.cos
          (d + e * x) + b + c * I.sin (d + e * x)) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp3.1, (zpow_ne_zero k1 hn1)⟩, ?_⟩
  have hx2 : (a * I.cos (d + e * x) + b + c * I.sin (d + e * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : I.cos (d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.sec_ne _ H6))
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (a * X1 + b + c * X2) ^ k1 = X4 at *
  field_simp <;> ring

theorem rule56_fractional_real : rule56.HoldsF .real := rule56_reduction Laws.real

theorem rule56_fractional_complex : rule56.HoldsF .complex := rule56_reduction Laws.complex

theorem rule57_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule57.conditions rule57.body rule57.result rule57.integrals := by
  refine L.reduction (derivative% rule57) rfl (by decide) fun env hc x hF => ?_
  simp only [rule57, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "m" = m at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10⟩ := hF
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.csc_ne _ H6)
  have hz1 : I.sin (d + e * x) ^ (-k1) = (I.sin (d + e * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.fn.csc_ne _ H6) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := (I.sin (d + e * x))⁻¹) (e := (k1 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show (I.sin (d + e * x))⁻¹ = I.sin (d + e * x) ^ (-1 : ℤ) by
          (generalize I.sin (d + e * x) = X1 at *; field_simp <;> ring), ← zpow_mul (I.sin
            (d + e * x)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn1 : a * I.sin (d + e * x) + b + c * I.cos (d + e * x) ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H10) (by
    rw [show a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
        (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) * (1 / I.sin (d + e * x)) by
        (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz2 : (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) ^ (-k1) = ((a * I.sin
      (d + e * x) + b + c * I.cos (d + e * x)) ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin
      (d + e * x))⁻¹)) (e := -(k1 : 𝕜)) (r := ((a * I.sin (d + e * x) + b + c * I.cos
      (d + e * x)) ^ k1)⁻¹ * I.sin (d + e * x) ^ k1) (-k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (by
      rw [show a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
          (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) * I.sin (d + e * x) ^ (-1 : ℤ) by
          (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin (d + e * x)),
            show (-1 : ℤ) * (-k1) = k1 by ring, hz2])
  have hn2 : b + a * I.sin (d + e * x) + c * I.cos (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  have hp3 := L.int_pow (v := b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (e := (k1 : 𝕜))
      (r := (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) ^ k1) k1 (hn2)
      (by push_cast; ring) (by
      rw [show b + a * I.sin (d + e * x) + c * I.cos (d + e * x) = (a * I.sin
          (d + e * x) + b + c * I.cos (d + e * x)) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp3.1, (zpow_ne_zero k1 hn1)⟩, ?_⟩
  have hx2 : (a * I.sin (d + e * x) + b + c * I.cos (d + e * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : I.sin (d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H6))
  generalize I.sin (d + e * x) = X1 at *
  generalize I.cos (d + e * x) = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (a * X1 + b + c * X2) ^ k1 = X4 at *
  field_simp <;> ring

theorem rule57_fractional_real : rule57.HoldsF .real := rule57_reduction Laws.real

theorem rule57_fractional_complex : rule57.HoldsF .complex := rule57_reduction Laws.complex

end

end OSR.Rubi.S4_1_6
