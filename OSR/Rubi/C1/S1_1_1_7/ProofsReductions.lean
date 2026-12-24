module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_7.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.7: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_1_1_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.reduction_near (derivative% rule3) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨hq1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : -(B * f) ≠ 0 := by
    rw [show -(B * f) = (-1) * B * f by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)
  obtain rfl : c = d * ((-1) * 2 * A * f + B * e) / -(B * f) := (eq_div_iff (hn1)).2
      (by linear_combination hq1)
  obtain ⟨H6, ⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn2 : b ^ 2 - 4 * a * 0 ≠ 0 := by
    rw [show b ^ 2 - 4 * a * 0 = b ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn3 : a + b * x ≠ 0 := fun h => E.quadratic a b 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn2
        (by linear_combination 1 * h)
  have hn4 : a + b * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hp1 := L.half_pow (v := a + b * x) (e := 3 * 2⁻¹) (r := I.root (a + b * x) 2 * (a + b * x)) 1
      (L.root_pow _ _ H6 hn4)
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn5 : d ^ 2 - 4 * ((2 * A * d * f - B * d * e) / (B * f)) * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * ((2 * A * d * f - B * d * e) / (B * f)) * 0 = d ^ 2 by
      (field_simp <;> ring)]
    exact pow_ne_zero _ H3
  have hn6 : 2 * A * f - B * e + B * f * x ≠ 0 := fun h => E.quadratic
      ((2 * A * d * f - B * d * e) / (B * f)) d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1.1) hn5
        (by linear_combination (norm := (field_simp; ring)) (d / (B * f)) * h)
  have hn7 : d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x ≠ 0 := by
    rw [show d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x =
      (d * (2 * A * f - B * e + B * f * x)) / (B * f) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (H3) (hn6)) (mul_ne_zero (H2) (H4))
  have hn8 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H5
  have hn9 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.2) hn8
        (by linear_combination 1 * h)
  have hn10 : g + h₀ * x ≠ 0 := fun h => hn9 (by linear_combination h)
  have hn11 : I.root (a + b * x) 2 * I.root (d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x) 2 *
      I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x) 2 *
      I.root (g + h₀ * x) 2 = I.root (d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x) 2 * I.root
      (a + b * x) 2 * I.root (g + h₀ * x) 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H7 hn7)) ((L.root_ne H6 hn4))) ((L.root_ne H9 hn10))
  have hn12 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn13 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1.2) hn12
        (by linear_combination 1 * h)
  have hn14 : e + f * x ≠ 0 := fun h => hn13 (by linear_combination h)
  have hn15 : I.root (a + b * x) 2 * (a + b * x) * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0
      := by
    rw [show I.root (a + b * x) 2 * (a + b * x) * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 =
      I.root (a + b * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (a + b * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne H6 hn4)) ((L.root_ne H8 hn14)))
      ((L.root_ne H9 hn10))) (hn3)
  have hn16 : d * f * h₀ * I.root (a + b * x) 2 ≠ 0 := by
    rw [show d * f * h₀ * I.root (a + b * x) 2 = d * f * h₀ * I.root (a + b * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) ((L.root_ne H6 hn4))
  refine ⟨⟨⟨H8, ⟨⟨H6, H7⟩, H9⟩, hn11⟩, H7, ⟨⟨Or.inr hp1.1, H8⟩, H9⟩, hn15⟩,
      ⟨⟨⟨⟨⟨⟨H7, H8⟩, H9⟩, H6, hn16⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)⟩, mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H5)⟩,
      ⟨⟨fun _ => hn7, fun _ => hn14⟩, fun _ => hn10⟩, fun _ => hn4⟩, ?_⟩
  have hs1 := L.root_sq _ H6
  refine eq_of_relation ((-A - B * x) / (I.root (d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x)
      2 * I.root (a + b * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2)) hs1 ?_
  have hs2 := L.root_sq _ H7
  refine eq_of_relation ((B * (2 * A * a ^ 2 * e * f ^ 2 * g * h₀ + 2 * A * a ^ 2 * e * f ^ 2 * h₀ ^
      2 * x + 2 * A * a ^ 2 * f ^ 3 * g * h₀ * x + 2 * A * a ^ 2 * f ^ 3 * h₀ ^ 2 * x ^ 2 - 2 * A *
      a * b * e ^ 2 * f * g * h₀ - 2 * A * a * b * e ^ 2 * f * h₀ ^ 2 * x - 2 * A * a * b * e * f ^
      2 * g ^ 2 - 4 * A * a * b * e * f ^ 2 * g * h₀ * x - 2 * A * a * b * e * f ^ 2 * h₀ ^ 2 * x ^
      2 + 2 * A * a * b * e * f * h₀ * I.root (e + f * x) 2 ^ 2 * I.root (g + h₀ * x) 2 ^ 2 - 2 * A
      * a * b * f ^ 3 * g ^ 2 * x - 2 * A * a * b * f ^ 3 * g * h₀ * x ^ 2 + 2 * A * a * b * f ^ 2 *
      g * I.root (e + f * x) 2 ^ 2 * I.root (g + h₀ * x) 2 ^ 2 + 4 * A * a * b * f ^ 2 * h₀ * x *
      I.root (e + f * x) 2 ^ 2 * I.root (g + h₀ * x) 2 ^ 2 + 2 * A * b ^ 2 * e ^ 2 * f * g ^ 2 + 2 *
      A * b ^ 2 * e ^ 2 * f * g * h₀ * x + 2 * A * b ^ 2 * e * f ^ 2 * g ^ 2 * x + 2 * A * b ^ 2 * e
      * f ^ 2 * g * h₀ * x ^ 2 - 2 * A * b ^ 2 * e * f * g * I.root (e + f * x) 2 ^ 2 * I.root
      (g + h₀ * x) 2 ^ 2 + 2 * A * b ^ 2 * f ^ 2 * h₀ * x ^ 2 * I.root (e + f * x) 2 ^ 2 * I.root
      (g + h₀ * x) 2 ^ 2 - B * a ^ 2 * e ^ 2 * f * g * h₀ - B * a ^ 2 * e ^ 2 * f * h₀ ^ 2 * x + B *
      a ^ 2 * f ^ 3 * g * h₀ * x ^ 2 + B * a ^ 2 * f ^ 3 * h₀ ^ 2 * x ^ 3 + B * a * b * e ^ 3 * g *
      h₀ + B * a * b * e ^ 3 * h₀ ^ 2 * x + B * a * b * e ^ 2 * f * g ^ 2 + B * a * b * e ^ 2 * f *
      g * h₀ * x - B * a * b * e ^ 2 * h₀ * I.root (e + f * x) 2 ^ 2 * I.root (g + h₀ * x) 2 ^ 2 - B
      * a * b * e * f ^ 2 * g * h₀ * x ^ 2 - B * a * b * e * f ^ 2 * h₀ ^ 2 * x ^ 3 - B * a * b * f
      ^ 3 * g ^ 2 * x ^ 2 - B * a * b * f ^ 3 * g * h₀ * x ^ 3 + 2 * B * a * b * f ^ 2 * g * x *
      I.root (e + f * x) 2 ^ 2 * I.root (g + h₀ * x) 2 ^ 2 + 3 * B * a * b * f ^ 2 * h₀ * x ^ 2 *
      I.root (e + f * x) 2 ^ 2 * I.root (g + h₀ * x) 2 ^ 2 - B * b ^ 2 * e ^ 3 * g ^ 2 - B * b ^ 2 *
      e ^ 3 * g * h₀ * x + B * b ^ 2 * e ^ 2 * g * I.root (e + f * x) 2 ^ 2 * I.root (g + h₀ * x) 2
      ^ 2 + B * b ^ 2 * e * f ^ 2 * g ^ 2 * x ^ 2 + B * b ^ 2 * e * f ^ 2 * g * h₀ * x ^ 3 + B * b ^
      2 * f ^ 2 * g * x ^ 2 * I.root (e + f * x) 2 ^ 2 * I.root (g + h₀ * x) 2 ^ 2 + 2 * B * b ^ 2 *
      f ^ 2 * h₀ * x ^ 3 * I.root (e + f * x) 2 ^ 2 * I.root (g + h₀ * x) 2 ^ 2)) /
      (2 * d * f * h₀ * I.root (d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x) 2 * I.root
      (a + b * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (a + b * x) * (e + f * x) *
      (g + h₀ * x) * (2 * A * f - B * e + B * f * x))) hs2 ?_
  have hs3 := L.root_sq _ H8
  refine eq_of_relation ((2 * A * a * b * e * f * h₀ * I.root (g + h₀ * x) 2 ^ 2 + 2 * A * a * b * f
      ^ 2 * g * I.root (g + h₀ * x) 2 ^ 2 + 4 * A * a * b * f ^ 2 * h₀ * x * I.root (g + h₀ * x) 2 ^
      2 - 2 * A * b ^ 2 * e * f * g * I.root (g + h₀ * x) 2 ^ 2 + 2 * A * b ^ 2 * f ^ 2 * h₀ * x ^ 2
      * I.root (g + h₀ * x) 2 ^ 2 + B * a ^ 2 * e * f * g * h₀ + B * a ^ 2 * e * f * h₀ ^ 2 * x + B
      * a ^ 2 * f ^ 2 * g * h₀ * x + B * a ^ 2 * f ^ 2 * h₀ ^ 2 * x ^ 2 - B * a * b * e ^ 2 * h₀ *
      I.root (g + h₀ * x) 2 ^ 2 - B * a * b * e * f * g ^ 2 + B * a * b * e * f * h₀ ^ 2 * x ^ 2 - B
      * a * b * f ^ 2 * g ^ 2 * x + 2 * B * a * b * f ^ 2 * g * x * I.root (g + h₀ * x) 2 ^ 2 + B *
      a * b * f ^ 2 * h₀ ^ 2 * x ^ 3 + 3 * B * a * b * f ^ 2 * h₀ * x ^ 2 * I.root (g + h₀ * x) 2 ^
      2 + B * b ^ 2 * e ^ 2 * g * I.root (g + h₀ * x) 2 ^ 2 - B * b ^ 2 * e * f * g ^ 2 * x - B * b
      ^ 2 * e * f * g * h₀ * x ^ 2 - B * b ^ 2 * f ^ 2 * g ^ 2 * x ^ 2 - B * b ^ 2 * f ^ 2 * g * h₀
      * x ^ 3 + B * b ^ 2 * f ^ 2 * g * x ^ 2 * I.root (g + h₀ * x) 2 ^ 2 + 2 * B * b ^ 2 * f ^ 2 *
      h₀ * x ^ 3 * I.root (g + h₀ * x) 2 ^ 2) / (2 * h₀ * I.root
      (d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x) 2 * I.root (a + b * x) 2 * I.root
      (e + f * x) 2 * I.root (g + h₀ * x) 2 * f ^ 2 * (a + b * x) * (e + f * x) * (g + h₀ * x))) hs3
      ?_
  have hs4 := L.root_sq _ H9
  refine eq_of_relation ((b * (2 * A * a * e * f * h₀ + 2 * A * a * f ^ 2 * g + 4 * A * a * f ^ 2 *
      h₀ * x - 2 * A * b * e * f * g + 2 * A * b * f ^ 2 * h₀ * x ^ 2 - B * a * e ^ 2 * h₀ + 2 * B *
      a * f ^ 2 * g * x + 3 * B * a * f ^ 2 * h₀ * x ^ 2 + B * b * e ^ 2 * g + B * b * f ^ 2 * g * x
      ^ 2 + 2 * B * b * f ^ 2 * h₀ * x ^ 3)) / (2 * h₀ * I.root
      (d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x) 2 * I.root (a + b * x) 2 * I.root
      (e + f * x) 2 * I.root (g + h₀ * x) 2 * f ^ 2 * (a + b * x) * (g + h₀ * x))) hs4 ?_
  have hx1 : I.root (d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x) 2 ≠ 0 := (L.root_ne H7 hn7)
  have hx2 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne H6 hn4)
  have hx3 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H8 hn14)
  have hx4 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H9 hn10)
  have hn17 : 2 * A * f - B * e + B * f * x ≠ 0 := fun h => hn6 (by linear_combination h)
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  generalize eD1 : d * ((-1) * 2 * A * f + B * e) / -(B * f) + d * x = D1 at *
  generalize eD2 : e + f * x = D2 at *
  generalize eD3 : g + h₀ * x = D3 at *
  generalize eD4 : a + b * x = D4 at *
  generalize eD5 : 2 * A * f - B * e + B * f * x = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_reduction Laws.real .real

theorem rule3_fractional_complex : rule3.HoldsF .complex := rule3_reduction Laws.complex .complex

end

end OSR.Rubi.S1_1_1_7
