module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR.Lp47AlgebraWeighted (WeightedStep weightedEnv single scaled)
open OSR.Lp49AlgebraKernels (split_quadratic sumlaw)
open OSR.Lp48AlgebraKernels (proportional)

omit [CharZero 𝕜] in
theorem rubi1213r144_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule81.conditions rule81.body
      rule81.result rule81.integrals := by
  intro env _ t source
  simpa [rule81, DefinedF, evalF, recEnv] using source

theorem rule81_fractional_real : rule81.HoldsF .real :=
  rubi1213r144_holdsF Interp.real PowerExt.real

theorem rule81_fractional_complex : rule81.HoldsF .complex :=
  rubi1213r144_holdsF Interp.complex PowerExt.complex

end

end OSR.Rubi.S1_2_1_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule83_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule83.conditions rule83.body rule83.result rule83.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule83, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, -, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = (-(k1 : 𝕜) - (k2 : 𝕜) - 1) / 2 := by linear_combination (1 / 2) * hq2
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H8, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rule83_fractional_real : rule83.HoldsF .real := rule83_linear Laws.real

theorem rule83_fractional_complex : rule83.HoldsF .complex := rule83_linear Laws.complex

theorem rule92_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule92.conditions rule92.body rule92.result rule92.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule92, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨hp1.1, H8⟩, H7, H8⟩, ⟨H1, H1⟩, ?_⟩
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  field_simp
  ring

theorem rule92_fractional_real : rule92.HoldsF .real := rule92_linear Laws.real

theorem rule92_fractional_complex : rule92.HoldsF .complex := rule92_linear Laws.complex

/-- RUBI 1.2.1.3 #155, with e f - d g ≠ 0. -/
def rule93_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_3_r155_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:155"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "f"))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e", "f", "g"]
  conditions := [.rat (.var "p"),
    .nint (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)]
  priority := 201870
  description := "RUBI 1.2.1.3 #155"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:155" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#155"

theorem rule93_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule93_nondegenerate.conditions rule93_nondegenerate.body rule93_nondegenerate.result rule93_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule93_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g at *
  obtain ⟨-, -, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : d + e * x ≠ 0 := fun h => H7 (by linear_combination (f + g * x) * h)
  have hn2 : d + e * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : f + g * x ≠ 0 := fun h => H7 (by linear_combination (d + e * x) * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn4⟩, ⟨mul_ne_zero (H3) (H5), mul_ne_zero (H3) (H5)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : f + g * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule93_nondegenerate_fractional_real : rule93_nondegenerate.HoldsF .real := rule93_nondegenerate_linear Laws.real

theorem rule93_nondegenerate_fractional_complex : rule93_nondegenerate.HoldsF .complex := rule93_nondegenerate_linear Laws.complex

theorem rule97_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule97.conditions rule97.body rule97.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule97, Conds, CondVal, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  refine (eventually_ne_zero_quadratic (a) (b) (c := c) H2 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule97_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule97.conditions (away rule97.body rule97.excluded) rule97.result rule97.integrals := by
  refine L.linear_near rule97.excluded (by decide) fun env hc x hN => ?_
  simp only [rule97, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H5, H6, H7⟩, Hx⟩ := hF
  have hr1 : f + g * x ≠ 0 := L.radicand_linear (a := f) (b := g) (f := fun y => f + g * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hn1 : d + e * x ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn2 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + b * x + c
        * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H5 Hx)) ((L.root_ne H6 hr1))) (hn1)
  have hn3 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c
        * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H5 Hx)) ((L.root_ne H6 hr1))
  refine ⟨⟨⟨⟨H6, H5⟩, hn2⟩, ⟨H6, H5⟩, hn3⟩, ⟨pow_ne_zero _ (H3), pow_ne_zero _ (H3)⟩, ?_⟩
  have hx1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne H5 Hx)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H6 hr1)
  have hn4 : d + e * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H5
  generalize I.root (f + g * x) 2 = X1 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X2 at *
  obtain rfl : f = -(g * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule97_v2fractional_real : CRule.HoldsFX rule97.heads rule97 .real :=
  ⟨by simp [Supported, rule97.heads], fun E _ => ⟨rule97_isolated (NearLaws.realWith E),
      rule97_linear (NearLaws.realWith E)⟩⟩

theorem rule97_v2fractional_complex : CRule.HoldsFX rule97.heads rule97 .complex :=
  ⟨by simp [Supported, rule97.heads], fun E _ => ⟨rule97_isolated (NearLaws.complexWith E),
      rule97_linear (NearLaws.complexWith E)⟩⟩

theorem rule100_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule100.conditions rule100.body rule100.result rule100.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule100, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.half_pow (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e
      * x)) 1 H5
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (a + b * x + c
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (f + g * x) 2 * h)
  have hn2 := L.of_root_ne H7 hn1
  have hn3 : -a - b * x - c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x + c * x ^ 2) 2 * h + 1 * L.root_sq _ H7)
  refine ⟨⟨⟨⟨hr1, H6⟩, H7, hn4⟩, hr1, ⟨H6, H7⟩, H8⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H5))
  have hn6 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn7 := L.of_root_ne H6 hn6
  have hn8 : -f - g * x ≠ 0 := fun h => hn7 (by linear_combination -h)
  have hn9 : I.root (f + g * x) 2 ≠ 0 := fun h => hn8 (by
    linear_combination -I.root (f + g * x) 2 * h + 1 * L.root_sq _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H6
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rule100_fractional_real : rule100.HoldsF .real := rule100_linear Laws.real

theorem rule100_fractional_complex : rule100.HoldsF .complex := rule100_linear Laws.complex

end

end OSR.Rubi.S1_2_1_3
