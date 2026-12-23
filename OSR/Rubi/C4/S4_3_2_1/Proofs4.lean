module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_3_2_1.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_2_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule59_nondegenerate : CRule := { rule59 with
  id := rule59.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rule59_nondegenerate.heads : List OSR.HeadSem := rule59.heads

theorem rule59_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule59_nondegenerate.conditions rule59_nondegenerate.body
        rule59_nondegenerate.result rule59_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule59_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule59_nondegenerate, rule59, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "p" = p, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d * I.tan (e + f * x)) (e := p + -1) (r := P.pow (d * I.tan
      (e + f * x)) p * (d * I.tan (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.tan (e + f * x)) p * h)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.tan (e + f * x)) p ^ (-k1) = (P.pow (d * I.tan (e + f * x)) p ^ k1)⁻¹ :=
      zpow_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.tan (e + f * x)) p) ^ (-k1) = (P.pow (d * I.tan
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.tan (e + f * x)) p = P.pow (d * I.tan (e + f * x)) p * c by
        ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.tan (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.tan (e + f * x)) p) n * ((P.pow (d * I.tan (e + f * x)) p ^ k1)⁻¹ *
      (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.tan (e + f * x)) p) n := (show c * P.pow (d * I.tan
      (e + f * x)) p = c * P.pow (d * I.tan (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.tan (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) := Mo.nested_one H4 hd1
      (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
        (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
        ((-k1)) * j + 0, by
        push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
          (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
          hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
          by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
          (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.tan (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.tan
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.tan (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.tan (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.tan
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.tan (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.tan (e + f * x)) p = P.pow (d * I.tan (e + f * x)) p * c by
        ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.tan (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.tan (e + f * x)) p) n * ((P.pow (d * I.tan
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.tan (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.tan (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r := P.pow
      (d * I.tan (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.tan (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := d * I.tan (e + f * x)) (e := n * p) (r := P.pow (d * I.tan
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.tan (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H3, H2⟩, H3, hp6.1⟩, ⟨⟨⟨hp2.1, ⟨H3, H4⟩, hp3.1⟩, ⟨H3, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.tan L.fn H3 rfl, fun _ => FnDeriv.tan L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.tan (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.tan (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.tan (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination I.tan (e + f * x) * h)
  have hn4 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination d * h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  field_simp
  ring

theorem rule59_nondegenerate_v2fractional_real : CRule.HoldsFX rule59_nondegenerate.heads
    rule59_nondegenerate .real :=
  ⟨by
      simp [Supported, rule59_nondegenerate.heads, rule59.heads],
        fun E _ => rule59_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

def rule60_nondegenerate : CRule := { rule60 with
  id := rule60.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rule60_nondegenerate.heads : List OSR.HeadSem := rule60.heads

theorem rule60_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule60_nondegenerate.conditions rule60_nondegenerate.body
        rule60_nondegenerate.result rule60_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule60_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule60_nondegenerate, rule60, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "p" = p, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d * I.fn .cot (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .cot
      (e + f * x)) p * (d * I.fn .cot (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .cot (e + f * x)) p * h)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .cot (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .cot (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .cot (e + f * x)) p = P.pow (d * I.fn .cot
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .cot (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .cot (e + f * x)) p) n * ((P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .cot (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .cot (e + f * x)) p = c * P.pow (d * I.fn .cot (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .cot (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .cot (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .cot (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .cot (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .cot (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .cot (e + f * x)) p = P.pow (d * I.fn .cot
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .cot (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .cot (e + f * x)) p) n * ((P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .cot (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .cot (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .cot (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .cot
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := d * I.fn .cot (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .cot
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H3, H2⟩, H3, hp6.1⟩, ⟨⟨⟨hp2.1, ⟨H3, H4⟩, hp3.1⟩, ⟨H3, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.cot L.fn H3 rfl, fun _ => FnDeriv.cot L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .cot (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .cot (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .cot (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : I.fn .cot (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H4)
      (by linear_combination d * h)
  have hn4 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .cot (e + f * x) * h)
  generalize I.fn .cot (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  field_simp
  ring

theorem rule60_nondegenerate_v2fractional_real : CRule.HoldsFX rule60_nondegenerate.heads
    rule60_nondegenerate .real :=
  ⟨by
      simp [Supported, rule60_nondegenerate.heads, rule60.heads],
        fun E _ => rule60_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule20_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" (rule20.imaginaryVar "ι").conditions (rule20.imaginaryVar "ι").body (rule20.imaginaryVar "ι").result (rule20.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule20.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule20, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  refine ⟨⟨⟨⟨H9, H8⟩, H9⟩, ⟨H9, H8⟩, H9⟩, ?_⟩
  refine eq_of_relation (-(P.pow (a + b * I.tan (e + f * x)) m * d * I.tan (e + f * x))) hq1 ?_
  ring

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule20.heads]) rule20 (by decide) (by decide)
      (rule20_reduction (Laws.complexWith E))⟩

end

end OSR.Rubi.S4_3_2_1
