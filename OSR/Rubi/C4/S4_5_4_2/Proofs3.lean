module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_4_2.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_4_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule45_nondegenerate : CRule := { rule45 with
  id := rule45.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rule45_nondegenerate.heads : List OSR.HeadSem := rule45.heads

theorem rule45_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule45_nondegenerate.conditions rule45_nondegenerate.body
        rule45_nondegenerate.result rule45_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule45_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule45_nondegenerate, rule45, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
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
      env "d" = d, env "p" = p, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .sec
      (e + f * x)) p * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .sec (e + f * x)) p * h)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .sec (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .sec (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .sec (e + f * x)) p = P.pow (d * I.fn .sec
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .sec (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .sec (e + f * x)) p) n * ((P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .sec (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .sec (e + f * x)) p = c * P.pow (d * I.fn .sec (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .sec (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .sec (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .sec (e + f * x)) p = P.pow (d * I.fn .sec
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .sec (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .sec (e + f * x)) p) n * ((P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .sec (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := d * I.fn .sec (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .sec
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨H7, H2⟩, H7, hp6.1⟩, H7, H7⟩, ⟨⟨⟨hp2.1, ⟨H7, H4⟩, hp3.1⟩, ⟨H7, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.sec L.fn H7 rfl, fun _ => FnDeriv.sec L.fn H7 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .sec (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .sec (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hx5 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.tan (e + f * x) = X8 at *
  field_simp
  ring

theorem rule45_nondegenerate_v2fractional_real : CRule.HoldsFX rule45_nondegenerate.heads
    rule45_nondegenerate .real :=
  ⟨by
      simp [Supported, rule45_nondegenerate.heads, rule45.heads],
        fun E _ => rule45_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

def rule46_nondegenerate : CRule := { rule46 with
  id := rule46.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rule46_nondegenerate.heads : List OSR.HeadSem := rule46.heads

theorem rule46_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule46_nondegenerate.conditions rule46_nondegenerate.body
        rule46_nondegenerate.result rule46_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule46_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule46_nondegenerate, rule46, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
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
      env "d" = d, env "p" = p, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) p * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .csc (e + f * x)) p * h)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .csc (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .csc (e + f * x)) p = c * P.pow (d * I.fn .csc (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := d * I.fn .csc (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .csc
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨H7, H2⟩, H7, hp6.1⟩, H7, H7⟩, ⟨⟨⟨hp2.1, ⟨H7, H4⟩, hp3.1⟩, ⟨H7, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.csc L.fn H7 rfl, fun _ => FnDeriv.csc L.fn H7 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .csc (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .csc (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .csc (e + f * x) * h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.fn .cot (e + f * x) = X8 at *
  field_simp
  ring

theorem rule46_nondegenerate_v2fractional_real : CRule.HoldsFX rule46_nondegenerate.heads
    rule46_nondegenerate .real :=
  ⟨by
      simp [Supported, rule46_nondegenerate.heads, rule46.heads],
        fun E _ => rule46_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

def rule47_nondegenerate : CRule := { rule47 with
  id := rule47.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rule47_nondegenerate.heads : List OSR.HeadSem := rule47.heads

theorem rule47_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule47_nondegenerate.conditions rule47_nondegenerate.body
        rule47_nondegenerate.result rule47_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule47_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule47_nondegenerate, rule47, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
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
      env "d" = d, env "p" = p, env "n" = n, env "A" = A, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .sec
      (e + f * x)) p * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .sec (e + f * x)) p * h)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .sec (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .sec (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .sec (e + f * x)) p = P.pow (d * I.fn .sec
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .sec (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .sec (e + f * x)) p) n * ((P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .sec (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .sec (e + f * x)) p = c * P.pow (d * I.fn .sec (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .sec (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .sec (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .sec (e + f * x)) p = P.pow (d * I.fn .sec
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .sec (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .sec (e + f * x)) p) n * ((P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .sec (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := d * I.fn .sec (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .sec
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨H6, H2⟩, H6, hp6.1⟩, H6⟩, ⟨⟨⟨hp2.1, ⟨H6, H4⟩, hp3.1⟩, ⟨H6, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.sec L.fn H6 rfl, fun _ => FnDeriv.sec L.fn H6 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .sec (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .sec (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hx5 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.tan (e + f * x) = X8 at *
  field_simp
  ring

theorem rule47_nondegenerate_v2fractional_real : CRule.HoldsFX rule47_nondegenerate.heads
    rule47_nondegenerate .real :=
  ⟨by
      simp [Supported, rule47_nondegenerate.heads, rule47.heads],
        fun E _ => rule47_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

def rule48_nondegenerate : CRule := { rule48 with
  id := rule48.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rule48_nondegenerate.heads : List OSR.HeadSem := rule48.heads

theorem rule48_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule48_nondegenerate.conditions rule48_nondegenerate.body
        rule48_nondegenerate.result rule48_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule48_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule48_nondegenerate, rule48, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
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
      env "d" = d, env "p" = p, env "n" = n, env "A" = A, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) p * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .csc (e + f * x)) p * h)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .csc (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .csc (e + f * x)) p = c * P.pow (d * I.fn .csc (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := d * I.fn .csc (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .csc
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨H6, H2⟩, H6, hp6.1⟩, H6⟩, ⟨⟨⟨hp2.1, ⟨H6, H4⟩, hp3.1⟩, ⟨H6, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.csc L.fn H6 rfl, fun _ => FnDeriv.csc L.fn H6 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .csc (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .csc (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .csc (e + f * x) * h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.fn .cot (e + f * x) = X8 at *
  field_simp
  ring

theorem rule48_nondegenerate_v2fractional_real : CRule.HoldsFX rule48_nondegenerate.heads
    rule48_nondegenerate .real :=
  ⟨by
      simp [Supported, rule48_nondegenerate.heads, rule48.heads],
        fun E _ => rule48_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

end

end OSR.Rubi.S4_5_4_2
