module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_4_1.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_4_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule28_nondegenerate : CRule := { rule28 with
  id := rule28.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "m")])), .or (.int (.app2 .mul (.var "m") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "a") (.int 0)))] }

noncomputable def rule28_nondegenerate.heads : List OSR.HeadSem := rule28.heads

theorem rule28_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
        rule28_nondegenerate.result rule28_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule28_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule28_nondegenerate, rule28, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "m" = m,
      env "A" = A, env "B" = B, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4, H5⟩ := hF
  have hp1 := L.shift (v := b * I.fn .sec (e + f * x)) (e := p + -1) (r := P.pow (b * I.fn .sec
      (e + f * x)) p * (b * I.fn .sec (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (b * I.fn .sec (e + f * x)) p * h)
  have hp2 := L.int_pow (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (b * I.fn .sec (e + f * x)) p ^ (-k1) = (P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a * P.pow (b * I.fn .sec (e + f * x)) p) ^ (-k1) = (P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (a ^ k1)⁻¹ := by
    rw [show a * P.pow (b * I.fn .sec (e + f * x)) p = P.pow (b * I.fn .sec
        (e + f * x)) p * a by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := a * P.pow (b * I.fn .sec (e + f * x)) p) (e := m + -1 * (k1 : 𝕜)) (r :=
      P.pow (a * P.pow (b * I.fn .sec (e + f * x)) p) m * ((P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (a ^ k1)⁻¹)) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (a * P.pow (b * I.fn .sec (e + f * x)) p) m := (show a * P.pow
      (b * I.fn .sec (e + f * x)) p = a * P.pow (b * I.fn .sec (e + f * x)) p by ring) ▸ H3
  have hl1 : P.powDefined (b * I.fn .sec (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H2 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (b * I.fn .sec (e + f * x)) p ^ (-k1 - 1) = (P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .sec (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : a ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a * P.pow (b * I.fn .sec (e + f * x)) p) ^ (-k1 - 1) = (P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .sec (e + f * x)) p)⁻¹ * ((a ^ k1)⁻¹ * a⁻¹) := by
    rw [show a * P.pow (b * I.fn .sec (e + f * x)) p = P.pow (b * I.fn .sec
        (e + f * x)) p * a by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := a * P.pow (b * I.fn .sec (e + f * x)) p) (e := m + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (a * P.pow (b * I.fn .sec (e + f * x)) p) m * ((P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .sec (e + f * x)) p)⁻¹ * ((a ^ k1)⁻¹ * a⁻¹))) 1
      (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := b * I.fn .sec (e + f * x)) (e := p * (m + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (b * I.fn .sec (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) * (b * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := b * I.fn .sec (e + f * x)) (e := m * p) (r := P.pow (b * I.fn .sec
      (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) * P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H2
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H5, hp6.1⟩, H5, H5⟩, ⟨⟨⟨hp2.1, ⟨H5, H2⟩, hp3.1⟩, ⟨H5, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.sec L.fn H5 rfl, fun _ => FnDeriv.sec L.fn H5 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (b * I.fn .sec (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (b * I.fn .sec (e + f * x)) p ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (b * I.fn .sec (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H2))
  have hx4 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hx5 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize P.pow (b * X1) p = X2 at *
  generalize P.pow (a * X2) m = X3 at *
  generalize a ^ k1 = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize P.pow (b * X1) (p * (m + -1 * (k1 : 𝕜))) = X6 at *
  generalize I.tan (e + f * x) = X7 at *
  field_simp
  ring

theorem rule28_nondegenerate_v2fractional_real : CRule.HoldsFX rule28_nondegenerate.heads
    rule28_nondegenerate .real :=
  ⟨by
      simp [Supported, rule28_nondegenerate.heads, rule28.heads],
        fun E _ => rule28_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

def rule29_nondegenerate : CRule := { rule29 with
  id := rule29.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "m")])), .or (.int (.app2 .mul (.var "m") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "a") (.int 0)))] }

noncomputable def rule29_nondegenerate.heads : List OSR.HeadSem := rule29.heads

theorem rule29_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions rule29_nondegenerate.body
        rule29_nondegenerate.result rule29_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule29_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule29_nondegenerate, rule29, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "m" = m,
      env "A" = A, env "B" = B, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4, H5⟩ := hF
  have hp1 := L.shift (v := b * I.fn .csc (e + f * x)) (e := p + -1) (r := P.pow (b * I.fn .csc
      (e + f * x)) p * (b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (b * I.fn .csc (e + f * x)) p * h)
  have hp2 := L.int_pow (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (b * I.fn .csc (e + f * x)) p ^ (-k1) = (P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a * P.pow (b * I.fn .csc (e + f * x)) p) ^ (-k1) = (P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (a ^ k1)⁻¹ := by
    rw [show a * P.pow (b * I.fn .csc (e + f * x)) p = P.pow (b * I.fn .csc
        (e + f * x)) p * a by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := a * P.pow (b * I.fn .csc (e + f * x)) p) (e := m + -1 * (k1 : 𝕜)) (r :=
      P.pow (a * P.pow (b * I.fn .csc (e + f * x)) p) m * ((P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (a ^ k1)⁻¹)) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (a * P.pow (b * I.fn .csc (e + f * x)) p) m := (show a * P.pow
      (b * I.fn .csc (e + f * x)) p = a * P.pow (b * I.fn .csc (e + f * x)) p by ring) ▸ H3
  have hl1 : P.powDefined (b * I.fn .csc (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H2 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (b * I.fn .csc (e + f * x)) p ^ (-k1 - 1) = (P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .csc (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : a ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a * P.pow (b * I.fn .csc (e + f * x)) p) ^ (-k1 - 1) = (P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .csc (e + f * x)) p)⁻¹ * ((a ^ k1)⁻¹ * a⁻¹) := by
    rw [show a * P.pow (b * I.fn .csc (e + f * x)) p = P.pow (b * I.fn .csc
        (e + f * x)) p * a by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := a * P.pow (b * I.fn .csc (e + f * x)) p) (e := m + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (a * P.pow (b * I.fn .csc (e + f * x)) p) m * ((P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .csc (e + f * x)) p)⁻¹ * ((a ^ k1)⁻¹ * a⁻¹))) 1
      (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := b * I.fn .csc (e + f * x)) (e := p * (m + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (b * I.fn .csc (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) * (b * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := b * I.fn .csc (e + f * x)) (e := m * p) (r := P.pow (b * I.fn .csc
      (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) * P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H2
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H5, hp6.1⟩, H5, H5⟩, ⟨⟨⟨hp2.1, ⟨H5, H2⟩, hp3.1⟩, ⟨H5, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.csc L.fn H5 rfl, fun _ => FnDeriv.csc L.fn H5 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (b * I.fn .csc (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (b * I.fn .csc (e + f * x)) p ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (b * I.fn .csc (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H2))
  have hx4 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .csc (e + f * x) * h)
  have hx5 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (b * X1) p = X2 at *
  generalize P.pow (a * X2) m = X3 at *
  generalize a ^ k1 = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize P.pow (b * X1) (p * (m + -1 * (k1 : 𝕜))) = X6 at *
  generalize I.fn .cot (e + f * x) = X7 at *
  field_simp
  ring

theorem rule29_nondegenerate_v2fractional_real : CRule.HoldsFX rule29_nondegenerate.heads
    rule29_nondegenerate .real :=
  ⟨by
      simp [Supported, rule29_nondegenerate.heads, rule29.heads],
        fun E _ => rule29_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

def rule30_nondegenerate : CRule := { rule30 with
  id := rule30.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "m")])), .or (.int (.app2 .mul (.var "m") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "a") (.int 0)))] }

noncomputable def rule30_nondegenerate.heads : List OSR.HeadSem := rule30.heads

theorem rule30_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions rule30_nondegenerate.body
        rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule30_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule30_nondegenerate, rule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "m" = m,
      env "A" = A, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := b * I.fn .sec (e + f * x)) (e := p + -1) (r := P.pow (b * I.fn .sec
      (e + f * x)) p * (b * I.fn .sec (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (b * I.fn .sec (e + f * x)) p * h)
  have hp2 := L.int_pow (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (b * I.fn .sec (e + f * x)) p ^ (-k1) = (P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a * P.pow (b * I.fn .sec (e + f * x)) p) ^ (-k1) = (P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (a ^ k1)⁻¹ := by
    rw [show a * P.pow (b * I.fn .sec (e + f * x)) p = P.pow (b * I.fn .sec
        (e + f * x)) p * a by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := a * P.pow (b * I.fn .sec (e + f * x)) p) (e := m + -1 * (k1 : 𝕜)) (r :=
      P.pow (a * P.pow (b * I.fn .sec (e + f * x)) p) m * ((P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (a ^ k1)⁻¹)) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (a * P.pow (b * I.fn .sec (e + f * x)) p) m := (show a * P.pow
      (b * I.fn .sec (e + f * x)) p = a * P.pow (b * I.fn .sec (e + f * x)) p by ring) ▸ H3
  have hl1 : P.powDefined (b * I.fn .sec (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H2 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (b * I.fn .sec (e + f * x)) p ^ (-k1 - 1) = (P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .sec (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : a ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a * P.pow (b * I.fn .sec (e + f * x)) p) ^ (-k1 - 1) = (P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .sec (e + f * x)) p)⁻¹ * ((a ^ k1)⁻¹ * a⁻¹) := by
    rw [show a * P.pow (b * I.fn .sec (e + f * x)) p = P.pow (b * I.fn .sec
        (e + f * x)) p * a by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := a * P.pow (b * I.fn .sec (e + f * x)) p) (e := m + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (a * P.pow (b * I.fn .sec (e + f * x)) p) m * ((P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .sec (e + f * x)) p)⁻¹ * ((a ^ k1)⁻¹ * a⁻¹))) 1
      (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := b * I.fn .sec (e + f * x)) (e := p * (m + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (b * I.fn .sec (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) * (b * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := b * I.fn .sec (e + f * x)) (e := m * p) (r := P.pow (b * I.fn .sec
      (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) * P.pow (b * I.fn .sec
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H2
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H4, hp6.1⟩, H4⟩, ⟨⟨⟨hp2.1, ⟨H4, H2⟩, hp3.1⟩, ⟨H4, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.sec L.fn H4 rfl, fun _ => FnDeriv.sec L.fn H4 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (b * I.fn .sec (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (b * I.fn .sec (e + f * x)) p ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (b * I.fn .sec (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H2))
  have hx4 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hx5 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize P.pow (b * X1) p = X2 at *
  generalize P.pow (a * X2) m = X3 at *
  generalize a ^ k1 = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize P.pow (b * X1) (p * (m + -1 * (k1 : 𝕜))) = X6 at *
  generalize I.tan (e + f * x) = X7 at *
  field_simp
  ring

theorem rule30_nondegenerate_v2fractional_real : CRule.HoldsFX rule30_nondegenerate.heads
    rule30_nondegenerate .real :=
  ⟨by
      simp [Supported, rule30_nondegenerate.heads, rule30.heads],
        fun E _ => rule30_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

def rule31_nondegenerate : CRule := { rule31 with
  id := rule31.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "m")])), .or (.int (.app2 .mul (.var "m") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "a") (.int 0)))] }

noncomputable def rule31_nondegenerate.heads : List OSR.HeadSem := rule31.heads

theorem rule31_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule31_nondegenerate.conditions rule31_nondegenerate.body
        rule31_nondegenerate.result rule31_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule31_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule31_nondegenerate, rule31, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "m" = m,
      env "A" = A, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := b * I.fn .csc (e + f * x)) (e := p + -1) (r := P.pow (b * I.fn .csc
      (e + f * x)) p * (b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (b * I.fn .csc (e + f * x)) p * h)
  have hp2 := L.int_pow (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (b * I.fn .csc (e + f * x)) p ^ (-k1) = (P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a * P.pow (b * I.fn .csc (e + f * x)) p) ^ (-k1) = (P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (a ^ k1)⁻¹ := by
    rw [show a * P.pow (b * I.fn .csc (e + f * x)) p = P.pow (b * I.fn .csc
        (e + f * x)) p * a by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := a * P.pow (b * I.fn .csc (e + f * x)) p) (e := m + -1 * (k1 : 𝕜)) (r :=
      P.pow (a * P.pow (b * I.fn .csc (e + f * x)) p) m * ((P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (a ^ k1)⁻¹)) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (a * P.pow (b * I.fn .csc (e + f * x)) p) m := (show a * P.pow
      (b * I.fn .csc (e + f * x)) p = a * P.pow (b * I.fn .csc (e + f * x)) p by ring) ▸ H3
  have hl1 : P.powDefined (b * I.fn .csc (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H2 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (b * I.fn .csc (e + f * x)) p ^ (-k1 - 1) = (P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .csc (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : a ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a * P.pow (b * I.fn .csc (e + f * x)) p) ^ (-k1 - 1) = (P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .csc (e + f * x)) p)⁻¹ * ((a ^ k1)⁻¹ * a⁻¹) := by
    rw [show a * P.pow (b * I.fn .csc (e + f * x)) p = P.pow (b * I.fn .csc
        (e + f * x)) p * a by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := a * P.pow (b * I.fn .csc (e + f * x)) p) (e := m + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (a * P.pow (b * I.fn .csc (e + f * x)) p) m * ((P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (b * I.fn .csc (e + f * x)) p)⁻¹ * ((a ^ k1)⁻¹ * a⁻¹))) 1
      (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := b * I.fn .csc (e + f * x)) (e := p * (m + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (b * I.fn .csc (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) * (b * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := b * I.fn .csc (e + f * x)) (e := m * p) (r := P.pow (b * I.fn .csc
      (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) * P.pow (b * I.fn .csc
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H2
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H4, hp6.1⟩, H4⟩, ⟨⟨⟨hp2.1, ⟨H4, H2⟩, hp3.1⟩, ⟨H4, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.csc L.fn H4 rfl, fun _ => FnDeriv.csc L.fn H4 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (b * I.fn .csc (e + f * x)) (p * (m + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (b * I.fn .csc (e + f * x)) p ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (b * I.fn .csc (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H2))
  have hx4 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .csc (e + f * x) * h)
  have hx5 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (b * X1) p = X2 at *
  generalize P.pow (a * X2) m = X3 at *
  generalize a ^ k1 = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize P.pow (b * X1) (p * (m + -1 * (k1 : 𝕜))) = X6 at *
  generalize I.fn .cot (e + f * x) = X7 at *
  field_simp
  ring

theorem rule31_nondegenerate_v2fractional_real : CRule.HoldsFX rule31_nondegenerate.heads
    rule31_nondegenerate .real :=
  ⟨by
      simp [Supported, rule31_nondegenerate.heads, rule31.heads],
        fun E _ => rule31_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

end

end OSR.Rubi.S4_5_4_1
