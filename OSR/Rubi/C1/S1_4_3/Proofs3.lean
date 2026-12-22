module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_4_3.Stated
public import OSR.Rule
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule62_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule62.x rule62.conditions rule62.body rule62.result
      rule62.integrals rule62.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn)
    (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.app2 _ (.var rfl) (.app2
    _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.int _)))) (.int _) (by decide))

theorem rule62_fractional_real : CRule.HoldsF rule62 .real :=
  rule62_substF PowerCalc.real PowerAlg.real

theorem rule62_fractional_complex : CRule.HoldsF rule62 .complex :=
  rule62_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule54_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  refine L.reduction (derivative% rule54) rfl (by decide) fun env hc x hF => ?_
  simp only [rule54, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 2 3 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 3) (e := 2 * 3⁻¹ + -1) (r := P.pow (a + b * x ^ 3) (2
      * 3⁻¹) * (a + b * x ^ 3)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 3) (e := 1 * 3⁻¹) (r := P.pow (a + b * x ^ 3) (2
      * 3⁻¹) ^ 2 * (a + b * x ^ 3)⁻¹) 2 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨Or.inr hp2.1,
      mul_ne_zero (pow_ne_zero _ ((L.pow_ne H5))) (inv_ne_zero ((L.pow.ne_zero _ _ H5)))⟩,
      Or.inr hp2.1, mul_ne_zero (H6) (mul_ne_zero (pow_ne_zero _ ((L.pow_ne H5))) (inv_ne_zero
          ((L.pow.ne_zero _ _ H5))))⟩, ⟨⟨⟨Or.inr H5, mul_ne_zero (by norm_num) (H4)⟩, pow_ne_zero _
          (H4)⟩, pow_ne_zero _ (H4)⟩, ?_⟩
  refine eq_of_relation ((-(a * d) + b * c * x ^ 2) / (d * P.pow (a + b * x ^ 3) (2 * 3⁻¹) ^ 2
      * (c + d * x) * (a + b * x ^ 3))) (pow_of_frac L H5 (q := 3) (k := 2) (by push_cast; ring)) ?_
  have hx1 : P.pow (a + b * x ^ 3) (2 * 3⁻¹) ≠ 0 := (L.pow_ne H5)
  have hx2 : a + b * x ^ 3 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (a + b * x ^ 3) (2 * 3⁻¹) = X1 at *
  generalize eD1 : a + b * x ^ 3 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule54_fractional_real : rule54.HoldsF .real := rule54_reduction Laws.real

theorem rule54_fractional_complex : rule54.HoldsF .complex := rule54_reduction Laws.complex

end

end OSR.Rubi.S1_4_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_4_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule63_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule63.conditions rule63.body rule63.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule63, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "a" = a,
      env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H2)).2 (by linear_combination hq1)
  have hn1 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (H2) (H3)
  have hd : ∀ᶠ y in 𝓝 x, P.powDefined y n := hN.mono fun y hy => by
    obtain ⟨⟨H, _, _⟩, _⟩ := hy
    exact H
  have hp := hd.self_of_nhds
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      L.eventually_ne_zero_pow (-(a * e ^ 2) + c ^ 2) (b := c * d) hn1 H4 hp] with y hy h
  exact ⟨hy, fun h0 => h (by linear_combination h0)⟩

theorem rule63_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule63.conditions (away rule63.body rule63.excluded) rule63.result rule63.integrals := by
  refine L.linear_near rule63.excluded (by decide) fun env hc x hN => ?_
  simp only [rule63, Away, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "a" = a,
      env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H2)).2 (by linear_combination hq1)
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H8, H9, H10⟩, H11⟩, _, Hx⟩ := hF
  have hr0 : a + a * d / c * P.pow x n ≠ 0 := fun h => H11 (by
    have h1 := L.root_sq _ H10
    rw [h] at h1
    have h2 : a * (c + d * P.pow x n) = c * (a + a * d / c * P.pow x n) := by field_simp
    have h3 := (mul_eq_zero.1 (h2.trans (by rw [h, mul_zero]))).resolve_left H6
    rw [h, h3, pow_eq_zero_iff two_ne_zero |>.1 h1, mul_zero, add_zero])
  have hn1 : -(P.pow x n * c * d) + a
      * e ^ 2 - c ^ 2 ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : (c ^ 2 + -1 * a * e ^ 2 + c * d * P.pow x n) * I.root (a + a * d / c
      * P.pow x n) 2 ≠ 0 := by
    rw [show (c ^ 2 + -1 * a * e ^ 2 + c * d * P.pow x n) * I.root (a + a * d / c
        * P.pow x n) 2 = (-1) * I.root (a + a * d / c * P.pow x n) 2 * (-(P.pow x n * c * d) + a
        * e ^ 2 - c ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne H10 hr0))) (hn1)
  refine ⟨⟨⟨H8, Hx⟩, ⟨H8, H8, H10⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hx2 : I.root (a + a * d / c * P.pow x n) 2 ≠ 0 := (L.root_ne H10 hr0)
  have hs1 : c * I.root (a + a * d / c * P.pow x n) 2 ^ 2 = a * (P.pow x n * d + c) := by
    rw [L.root_sq _ H10]; field_simp; ring
  have hn3 : P.pow x n * d + c ≠ 0 := fun h => hr0 (by
    rw [show a + a * d / c * P.pow x n = (P.pow x n * d + c)
        * (a / c) by (generalize P.pow x n = X1 at *; field_simp; ring), h, zero_mul])
  have hd1 : (P.pow x n * d + c) ≠ 0 := hn3
  generalize P.pow x n = X1 at *
  generalize I.root (a + a * d / c * X1) 2 = X2 at *
  obtain rfl : a = c * X2 ^ 2 / (X1 * d + c) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H6).1
  generalize eD1 : c ^ 2 + -1 * (c * X2 ^ 2 / (X1 * d + c)) * e ^ 2 + c * d * X1 = D1 at *
  generalize eD2 : c + d * X1 + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule63_v2fractional_real : CRule.HoldsFX rule63.heads rule63 .real :=
  ⟨by simp [Supported, rule63.heads], fun E _ => ⟨rule63_isolated (NearLaws.realWith E),
      rule63_linear (NearLaws.realWith E)⟩⟩

theorem rule63_v2fractional_complex : CRule.HoldsFX rule63.heads rule63 .complex :=
  ⟨by simp [Supported, rule63.heads], fun E _ => ⟨rule63_isolated (NearLaws.complexWith E),
      rule63_linear (NearLaws.complexWith E)⟩⟩

end

end OSR.Rubi.S1_4_3
