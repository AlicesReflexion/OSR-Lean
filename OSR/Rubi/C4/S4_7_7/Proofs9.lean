module

public import OSR.Rubi.C4.S4_7_7.Proofs1
public import OSR.Rubi.C4.S4_7_7.Proofs2

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs for every exponent -/

namespace OSR.Rubi.S4_7_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule17` with the condition `e ≠ 0`, which is necessary: for `e = 0` the result divides by 0.
For `b c = 0` the exponential is a constant; then `F` is positive (over `ℝ` it always is). -/
def rule17_nondegenerate : CRule := {rule17 with
  id := rule17.id ++ "_nondegenerate"
  conditions := rule17.conditions ++ [.ne (.var "e") (.int 0),
    .or (.ne (.app2 .mul (.var "b") (.var "c")) (.int 0)) (.gt (.var "F") (.int 0))]}

theorem rule17_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions rule17_nondegenerate.body
        rule17_nondegenerate.result rule17_nondegenerate.integrals := by
  refine L.reduction_exp (derivative% rule17_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule17_nondegenerate, rule17, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H6, Hd⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := I.fn .sec (d + e * x)) (e := n + -1 * 2) (r := P.pow (I.fn .sec
      (d + e * x)) n * (I.fn .sec (d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .sec (d + e * x)) (e := n + -1 * 1) (r := P.pow (I.fn .sec
      (d + e * x)) n * (I.fn .sec (d + e * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .sec (d + e * x)) (e := n + -1 * 2 + -1) (r := P.pow (I.fn .sec
      (d + e * x)) n * (I.fn .sec (d + e * x) ^ 3)⁻¹) 1 (-3) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.fn .sec (d + e * x)) (e := n + -1 * 1 + -1) (r := P.pow (I.fn .sec
      (d + e * x)) n * (I.fn .sec (d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hb1p : ∀ p, P.powDefined F p := by
    rcases Hd with hn1 | hn1
    · exact (K.defined F (a * c) (b * c) 0 x
          (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)).2
    · exact fun p => L.root_pow F p (L.root_of_pos F hn1).1 (L.root_of_pos F hn1).2
  have hn2 : n - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : e ^ 2 * (n + -1 * 1) * (n + -1 * 2) ≠ 0 := by
    rw [show e ^ 2 * (n + -1 * 1) * (n + -1 * 2) = (n - 2) * (n - 1) * e ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((sub_ne_zero.2 H3)) (hn2)) (pow_ne_zero _ H6)
  have hn4 : e * (n + -1 * 1) ≠ 0 := by
    rw [show e * (n + -1 * 1) = (n - 1) * e by ring]
    exact mul_ne_zero (hn2) (H6)
  refine ⟨⟨H7, H8, hp1.1⟩, ⟨⟨⟨⟨⟨⟨H1, H7⟩, H8, hp1.1⟩, hn3⟩, ⟨H7, H8, hp2.1⟩, hn4⟩, H1, hn3⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => FnDeriv.sec L.fn H8 rfl⟩,
      fun _ => FnDeriv.sec L.fn H8 rfl⟩, fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, H1,
      hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide), fun h => absurd h
      (by decide)⟩, ⟨fun _ => ⟨rfl, H1, hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_relation ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .sec (d + e * x)) n *
      (b * c * I.ln F - e * n * I.fn .sec (d + e * x) * I.sin (d + e * x) + e * I.fn .sec
      (d + e * x) * I.sin (d + e * x)))) / ((n - 1) * e * I.fn .sec (d + e * x) ^ 2)) (L.fn.tan_sec
      (d + e * x)) ?_
  refine eq_of_relation ((P.pow F (c * (a + b * x)) * P.pow (I.fn .sec (d + e * x)) n) /
      ((n - 1) * I.fn .sec (d + e * x))) (L.fn.cos_sec (d + e * x)) ?_
  refine eq_of_relation (P.pow F (c * (a + b * x)) * P.pow (I.fn .sec (d + e * x)) n)
      (L.fn.sin_sq_sec (d + e * x)) ?_
  have hx1 : I.fn .sec (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn6 : n + -1 * 2 ≠ 0 := fun h => (sub_ne_zero.2 H3) (by linear_combination h)
  rw [show n - 1 = n + -1 * 1 by ring]
  generalize I.ln F = X1 at *
  generalize I.fn .sec (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.tan (d + e * x) = X5 at *
  generalize I.sin (d + e * x) = X6 at *
  generalize I.cos (d + e * x) = X7 at *
  generalize eD1 : n + -1 * 1 = D1 at *
  generalize eD2 : n + -1 * 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF .real :=
    rule17_nondegenerate_reduction Laws.real .real (.real .none)

theorem rule17_nondegenerate_fractional_complex : rule17_nondegenerate.HoldsF .complex :=
    rule17_nondegenerate_reduction Laws.complex .complex (.complex .none)

/-- `rule18` with the condition `e ≠ 0`, which is necessary: for `e = 0` the result divides by 0.
For `b c = 0` the exponential is a constant; then `F` is positive (over `ℝ` it always is). -/
def rule18_nondegenerate : CRule := {rule18 with
  id := rule18.id ++ "_nondegenerate"
  conditions := rule18.conditions ++ [.ne (.var "e") (.int 0),
    .or (.ne (.app2 .mul (.var "b") (.var "c")) (.int 0)) (.gt (.var "F") (.int 0))]}

theorem rule18_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule18_nondegenerate.conditions rule18_nondegenerate.body
        rule18_nondegenerate.result rule18_nondegenerate.integrals := by
  refine L.reduction_exp (derivative% rule18_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule18_nondegenerate, rule18, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H6, Hd⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 2) (r := P.pow (I.fn .csc
      (d + e * x)) n * (I.fn .csc (d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 1) (r := P.pow (I.fn .csc
      (d + e * x)) n * (I.fn .csc (d + e * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 2 + -1) (r := P.pow (I.fn .csc
      (d + e * x)) n * (I.fn .csc (d + e * x) ^ 3)⁻¹) 1 (-3) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 1 + -1) (r := P.pow (I.fn .csc
      (d + e * x)) n * (I.fn .csc (d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hb1p : ∀ p, P.powDefined F p := by
    rcases Hd with hn1 | hn1
    · exact (K.defined F (a * c) (b * c) 0 x
          (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)).2
    · exact fun p => L.root_pow F p (L.root_of_pos F hn1).1 (L.root_of_pos F hn1).2
  have hn2 : n - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : e ^ 2 * (n + -1 * 1) * (n + -1 * 2) ≠ 0 := by
    rw [show e ^ 2 * (n + -1 * 1) * (n + -1 * 2) = (n - 2) * (n - 1) * e ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((sub_ne_zero.2 H3)) (hn2)) (pow_ne_zero _ H6)
  have hn4 : e * (n + -1 * 1) ≠ 0 := by
    rw [show e * (n + -1 * 1) = (n - 1) * e by ring]
    exact mul_ne_zero (hn2) (H6)
  refine ⟨⟨H7, H8, hp1.1⟩, ⟨⟨⟨⟨⟨⟨H1, H7⟩, H8, hp1.1⟩, hn3⟩, ⟨H7, H8, hp2.1⟩, hn4⟩, H1, hn3⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => FnDeriv.csc L.fn H8 rfl⟩,
      fun _ => FnDeriv.csc L.fn H8 rfl⟩, fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, H1,
      hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide), fun h => absurd h
      (by decide)⟩, ⟨fun _ => ⟨rfl, H1, hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_relation ((P.pow F (c * (a + b * x)) * P.pow (I.fn .csc (d + e * x)) n *
      (b * c * I.ln F + I.cos (d + e * x) * I.fn .csc (d + e * x) * e * n - I.cos
      (d + e * x) * I.fn .csc (d + e * x) * e)) / ((n - 1) * e * I.fn .csc (d + e * x) ^ 2))
      (L.fn.cot_csc (d + e * x)) ?_
  refine eq_of_relation ((P.pow F (c * (a + b * x)) * P.pow (I.fn .csc (d + e * x)) n) /
      ((n - 1) * I.fn .csc (d + e * x))) (L.fn.sin_csc (d + e * x)) ?_
  refine eq_of_relation (P.pow F (c * (a + b * x)) * P.pow (I.fn .csc (d + e * x)) n)
      (L.fn.cos_sq_csc (d + e * x)) ?_
  have hx1 : I.fn .csc (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn6 : n + -1 * 2 ≠ 0 := fun h => (sub_ne_zero.2 H3) (by linear_combination h)
  rw [show n - 1 = n + -1 * 1 by ring]
  generalize I.ln F = X1 at *
  generalize I.fn .csc (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.fn .cot (d + e * x) = X5 at *
  generalize I.cos (d + e * x) = X6 at *
  generalize I.sin (d + e * x) = X7 at *
  generalize eD1 : n + -1 * 1 = D1 at *
  generalize eD2 : n + -1 * 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF .real :=
    rule18_nondegenerate_reduction Laws.real .real (.real .none)

theorem rule18_nondegenerate_fractional_complex : rule18_nondegenerate.HoldsF .complex :=
    rule18_nondegenerate_reduction Laws.complex .complex (.complex .none)

theorem rule28_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule28, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hq, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have e1 : f + g * I.cos (d + e * x) = 2 * f * I.cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h := L.fn.cos_two (d * 2⁻¹ + e * x * 2⁻¹)
    rw [show 2 * (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at h
    rw [h]
    linear_combination (-1 + 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hq - 2 * f * L.fn.sq
        (d * 2⁻¹ + e * x * 2⁻¹)
  have h3 := L.pow.ne_zero _ _ h2
  rw [e1] at h3 ⊢
  have hf : f ≠ 0 := fun h => h3 (by rw [h]; ring)
  have hs : I.cos (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := fun h => h3 (by rw [h]; ring)
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; rfl
  rw [e2]
  refine ⟨⟨h1, L.pow.int_defined _ _ hs⟩, ⟨L.pow.int_defined _ _ two_ne_zero,
      L.pow.int_defined _ _ hf⟩, ?_⟩
  simp only [L.pow.pow_int, mul_zpow, zpow_mul]
  rw [zpow_ofNat, ← zpow_natCast, zpow_comm]
  ring

theorem rule28_fractional_real : rule28.HoldsF .real := rule28_linear Laws.real

theorem rule28_fractional_complex : rule28.HoldsF .complex := rule28_linear Laws.complex

theorem rule29_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule29, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hq, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have e1 : f + g * I.cos (d + e * x) = 2 * f * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h := L.fn.cos_two (d * 2⁻¹ + e * x * 2⁻¹)
    rw [show 2 * (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at h
    rw [h]
    linear_combination (1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hq
  have h3 := L.pow.ne_zero _ _ h2
  rw [e1] at h3 ⊢
  have hf : f ≠ 0 := fun h => h3 (by rw [h]; ring)
  have hs : I.sin (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := fun h => h3 (by rw [h]; ring)
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; rfl
  rw [e2]
  refine ⟨⟨h1, L.pow.int_defined _ _ hs⟩, ⟨L.pow.int_defined _ _ two_ne_zero,
      L.pow.int_defined _ _ hf⟩, ?_⟩
  simp only [L.pow.pow_int, mul_zpow, zpow_mul]
  rw [zpow_ofNat, ← zpow_natCast, zpow_comm]
  ring

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_linear Laws.real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_linear Laws.complex

end OSR.Rubi.S4_7_7
