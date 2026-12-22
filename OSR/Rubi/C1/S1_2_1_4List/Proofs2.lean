module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_1_4List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_4List

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #38: rewriting as the same integral. -/
theorem rubi1214r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule38.conditions
      listRule38.body listRule38.result
      listRule38.integrals := by
  intro env hcs t hF
  simp [listRule38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule38_fractional_real : listRule38.HoldsF .real :=
  rubi1214r38_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule38_fractional_complex : listRule38.HoldsF .complex :=
  rubi1214r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #40: rewriting as the same integral. -/
theorem rubi1214r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule40.conditions
      listRule40.body listRule40.result
      listRule40.integrals := by
  intro env hcs t hF
  simp [listRule40, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule40_fractional_real : listRule40.HoldsF .real :=
  rubi1214r40_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule40_fractional_complex : listRule40.HoldsF .complex :=
  rubi1214r40_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #41: rewriting as another integral. -/
theorem rubi1214r41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule41.conditions
      listRule41.body listRule41.result
      listRule41.integrals := by
  intro env hcs t hF
  simp [listRule41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, he1, -, he2, hi1, ho1, hi2, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * t + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) n = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + b * t + c * t ^ 2 = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : b ^ 2 + -(4 * a * c) = w2 at *
  field_simp

theorem listRule41_fractional_real : listRule41.HoldsF .real :=
  rubi1214r41_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule41_fractional_complex : listRule41.HoldsF .complex :=
  rubi1214r41_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #42: rewriting as another integral. -/
theorem rubi1214r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule42.conditions
      listRule42.body listRule42.result
      listRule42.integrals := by
  intro env hcs t hF
  simp [listRule42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, he1, -, he2, hi1, ho1, hi2, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) n = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + c * t ^ 2 = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  field_simp

theorem listRule42_fractional_real : listRule42.HoldsF .real :=
  rubi1214r42_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule42_fractional_complex : listRule42.HoldsF .complex :=
  rubi1214r42_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #47: rewriting as the same integral. -/
theorem rubi1214r47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule47.conditions
      listRule47.body listRule47.result
      listRule47.integrals := by
  intro env hcs t hF
  simp [listRule47, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule47_fractional_real : listRule47.HoldsF .real :=
  rubi1214r47_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule47_fractional_complex : listRule47.HoldsF .complex :=
  rubi1214r47_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #48: rewriting as the same integral. -/
theorem rubi1214r48_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule48.conditions
      listRule48.body listRule48.result
      listRule48.integrals := by
  intro env hcs t hF
  simp [listRule48, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule48_fractional_real : listRule48.HoldsF .real :=
  rubi1214r48_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule48_fractional_complex : listRule48.HoldsF .complex :=
  rubi1214r48_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1214r49` with the condition `e ≠ 0`. -/
def listRule49_nondegenerate : CRule :=
  { listRule49 with
    id := listRule49.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .rat (.var "p"),
    .nint (.var "p"),
    .gt (.var "p") (.int 0)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #49: splitting into two integrals. -/
theorem rubi1214r49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule49_nondegenerate.conditions
      listRule49_nondegenerate.body
        listRule49_nondegenerate.result
      listRule49_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule49_nondegenerate, listRule49, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ho1, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬f + g * x = 0 ∨ P.powDefined (f + g * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + (-1)) = P.pow (a + b * t + c * t ^ 2) p /
    (a + b * t + c * t ^ 2) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t + c * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz4 : f + g * t = z4 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : b ^ 2 + -(4 * a * c) = w2 at *
  generalize hw3 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz3 hz4
  grind

theorem listRule49_nondegenerate_fractional_real : listRule49_nondegenerate.HoldsF .real
  :=
  rubi1214r49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule49_nondegenerate_fractional_complex : listRule49_nondegenerate.HoldsF
  .complex :=
  rubi1214r49Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1214r50` with the condition `e ≠ 0`. -/
def listRule50_nondegenerate : CRule :=
  { listRule50 with
    id := listRule50.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .rat (.var "p"),
    .nint (.var "p"),
    .gt (.var "p") (.int 0)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #50: splitting into two integrals. -/
theorem rubi1214r50Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule50_nondegenerate.conditions
      listRule50_nondegenerate.body
        listRule50_nondegenerate.result
      listRule50_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule50_nondegenerate, listRule50, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, -, -, ho1, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬f + g * x = 0 ∨ P.powDefined (f + g * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + (-1)) = P.pow (a + c * t ^ 2) p / (a + c * t ^ 2) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 2) p = W2 at *
  generalize hz1 : a + c * t ^ 2 = z1 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz4 : f + g * t = z4 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : c * d ^ 2 + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3 hz4
  grind

theorem listRule50_nondegenerate_fractional_real : listRule50_nondegenerate.HoldsF .real
  :=
  rubi1214r50Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule50_nondegenerate_fractional_complex : listRule50_nondegenerate.HoldsF
  .complex :=
  rubi1214r50Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule26_old_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule26_old.conditions listRule26_old.body listRule26_old.result
        listRule26_old.integrals := by
  refine L.reduction (derivative% listRule26_old) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule26_old, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, hq1, Ho1, hq2, Hg1, H3, -, H4, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p)
      * ((d + e * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : n + p + 1 ≠ 0 := fun h => H3 (by linear_combination -1 * h)
  have hn3 : c * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show c * ((-p) + -1 * n + -1 * 1) = (-1) * c * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H9)) (hn2)
  have hn4 : c * e * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show c * e * ((-p) + -1 * n + -1 * 1) = (-1) * c * e * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H9)) (H5)) (hn2)
  refine ⟨⟨⟨H10, hp6.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, H11⟩, hp2.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule26_old_fractional_real : listRule26_old.HoldsF .real :=
    listRule26_old_reduction Laws.real

theorem listRule26_old_fractional_complex : listRule26_old.HoldsF .complex :=
    listRule26_old_reduction Laws.complex

theorem listRule27_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule27.conditions listRule27.body listRule27.result
        listRule27.integrals := by
  refine L.reduction (derivative% listRule27) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule27, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, Ho1, hq2, Hg1, H2, -, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p)
      * ((d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : n + p + 1 ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hn3 : c * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show c * ((-p) + -1 * n + -1 * 1) = (-1) * c * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (hn2)
  have hn4 : e * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show e * ((-p) + -1 * n + -1 * 1) = (-1) * e * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)
  refine ⟨⟨⟨H9, hp6.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, H10⟩, hp2.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule27_fractional_real : listRule27.HoldsF .real := listRule27_reduction Laws.real

theorem listRule27_fractional_complex : listRule27.HoldsF .complex :=
    listRule27_reduction Laws.complex

/-- `listRule28` where the denominators of the result are not zero. -/
def listRule28_nondegenerate : CRule := {listRule28 with
  id := listRule28.id ++ "_nondegenerate"
  conditions := listRule28.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul
      (.var "b") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "e")) (.var "f"))) (.int 0)]}

theorem listRule28_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule28_nondegenerate.conditions listRule28_nondegenerate.body
        listRule28_nondegenerate.result listRule28_nondegenerate.integrals := by
  refine L.reduction (derivative% listRule28_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule28_nondegenerate, listRule28, List.cons_append, List.nil_append, Conds,
    CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, hq1, Ho1, hq2, Ho2, ⟨k1, hi1⟩, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -(k1 : 𝕜) / 2 := by linear_combination hq2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-(k1 : 𝕜) / 2) + -1 * 1) (r := P.pow (d + e
      * x) (-(k1 : 𝕜) / 2) * (d + e * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := (-(k1 : 𝕜) / 2) + -1 * 1 + -1) (r := P.pow (d + e
      * x) (-(k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H9 (by linear_combination h)
  have hn4 : (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) ≠ 0 := by
    rw [show (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) = (-1) * (n + 1) * (b * e * g - c
        * d * g - c * e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨⟨H10, hp2.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn6 : c * e * f + c * d * g + -1 * b * e * g ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow (d + e * x) (-(k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (f + g * x) n = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g + -1 * b * e * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule28_nondegenerate_fractional_real : listRule28_nondegenerate.HoldsF .real :=
    listRule28_nondegenerate_reduction Laws.real .real

theorem listRule28_nondegenerate_fractional_complex : listRule28_nondegenerate.HoldsF .complex :=
    listRule28_nondegenerate_reduction Laws.complex .complex

/-- `listRule29` where the denominators of the result are not zero. -/
def listRule29_nondegenerate : CRule := {listRule29 with
  id := listRule29.id ++ "_nondegenerate"
  conditions := listRule29.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "d") (.var "g"))
      (.app2 .mul (.var "e") (.var "f"))) (.int 0)]}

theorem listRule29_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule29_nondegenerate.conditions listRule29_nondegenerate.body
        listRule29_nondegenerate.result listRule29_nondegenerate.integrals := by
  refine L.reduction (derivative% listRule29_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule29_nondegenerate, listRule29, List.cons_append, List.nil_append, Conds,
    CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, Ho1, hq2, Ho2, ⟨k1, hi1⟩, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -(k1 : 𝕜) / 2 := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-(k1 : 𝕜) / 2) + -1 * 1) (r := P.pow (d + e
      * x) (-(k1 : 𝕜) / 2) * (d + e * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := (-(k1 : 𝕜) / 2) + -1 * 1 + -1) (r := P.pow (d + e
      * x) (-(k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : (n + 1) * (c * e * f + c * d * g) ≠ 0 := by
    rw [show (n + 1) * (c * e * f + c * d * g) = (n + 1) * c * (d * g + e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (H7)) (H8)
  have hn4 : (n + 1) * (e * f + d * g) ≠ 0 := by
    rw [show (n + 1) * (e * f + d * g) = (n + 1) * (d * g + e * f) by ring]
    exact mul_ne_zero (hn2) (H8)
  refine ⟨⟨⟨H9, hp2.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn6 : c * e * f + c * d * g ≠ 0 := by
    rw [show c * e * f + c * d * g = c * (d * g + e * f) by ring]
    exact mul_ne_zero (H7) (H8)
  have hn7 : e * f + d * g ≠ 0 := fun h => H8 (by linear_combination h)
  generalize P.pow (d + e * x) (-(k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (f + g * x) n = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g = D3 at *
  generalize eD4 : e * f + d * g = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem listRule29_nondegenerate_fractional_real : listRule29_nondegenerate.HoldsF .real :=
    listRule29_nondegenerate_reduction Laws.real .real

theorem listRule29_nondegenerate_fractional_complex : listRule29_nondegenerate.HoldsF .complex :=
    listRule29_nondegenerate_reduction Laws.complex .complex

/-- `listRule34` where the denominators of the result are not zero. -/
def listRule34_nondegenerate : CRule := {listRule34 with
  id := listRule34.id ++ "_nondegenerate"
  conditions := listRule34.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul
      (.var "b") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "e")) (.var "f"))) (.int 0)]}

theorem listRule34_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule34_nondegenerate.conditions listRule34_nondegenerate.body
        listRule34_nondegenerate.result listRule34_nondegenerate.integrals := by
  refine L.reduction (derivative% listRule34_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule34_nondegenerate, listRule34, List.cons_append, List.nil_append, Conds,
    CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, hq1, Ho1, hq2, Ho2, ⟨k1, hi1⟩, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = (2 - (k1 : 𝕜)) / 2 := by linear_combination hq2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 2) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1
      * 2 + -1) (r := P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 1) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * (d + e * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H9 (by linear_combination h)
  have hn4 : g * (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) ≠ 0 := by
    rw [show g * (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) = (-1) * (n + 1) * g * (b * e
        * g - c * d * g - c * e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H6)) (hn3)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn6 : c * e * f + c * d * g + -1 * b * e * g ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g + -1 * b * e * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule34_nondegenerate_fractional_real : listRule34_nondegenerate.HoldsF .real :=
    listRule34_nondegenerate_reduction Laws.real .real

theorem listRule34_nondegenerate_fractional_complex : listRule34_nondegenerate.HoldsF .complex :=
    listRule34_nondegenerate_reduction Laws.complex .complex

/-- `listRule35` where the denominators of the result are not zero. -/
def listRule35_nondegenerate : CRule := {listRule35 with
  id := listRule35.id ++ "_nondegenerate"
  conditions := listRule35.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "d") (.var "g"))
      (.app2 .mul (.var "e") (.var "f"))) (.int 0)]}

theorem listRule35_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule35_nondegenerate.conditions listRule35_nondegenerate.body
        listRule35_nondegenerate.result listRule35_nondegenerate.integrals := by
  refine L.reduction (derivative% listRule35_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule35_nondegenerate, listRule35, List.cons_append, List.nil_append, Conds,
    CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, Ho1, hq2, Ho2, ⟨k1, hi1⟩, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = (2 - (k1 : 𝕜)) / 2 := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 2) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1
      * 2 + -1) (r := P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 1) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * (d + e * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : c * g * (n + 1) * (e * f + d * g) ≠ 0 := by
    rw [show c * g * (n + 1) * (e * f + d * g) = (n + 1) * c * g * (d * g + e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn2) (H7)) (H5)) (H8)
  have hn4 : g * (n + 1) * (e * f + d * g) ≠ 0 := by
    rw [show g * (n + 1) * (e * f + d * g) = (n + 1) * g * (d * g + e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (H5)) (H8)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn6 : e * f + d * g ≠ 0 := fun h => H8 (by linear_combination h)
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : e * f + d * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule35_nondegenerate_fractional_real : listRule35_nondegenerate.HoldsF .real :=
    listRule35_nondegenerate_reduction Laws.real .real

theorem listRule35_nondegenerate_fractional_complex : listRule35_nondegenerate.HoldsF .complex :=
    listRule35_nondegenerate_reduction Laws.complex .complex

/-- `listRule36` where the denominators of the result are not zero. -/
def listRule36_nondegenerate : CRule := {listRule36 with
  id := listRule36.id ++ "_nondegenerate"
  conditions := listRule36.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.int 2)
      (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 4)) (.int 0)]}

theorem listRule36_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule36_nondegenerate.conditions listRule36_nondegenerate.body
        listRule36_nondegenerate.result listRule36_nondegenerate.integrals := by
  refine L.reduction (derivative% listRule36_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule36_nondegenerate, listRule36, List.cons_append, List.nil_append, Conds,
    CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, hq1, Ho1, hq2, -, ⟨k1, hi1⟩, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = (2 - (k1 : 𝕜)) / 2 := by linear_combination hq2
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 2) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1
      * 2 + -1) (r := P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 1) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * (d + e * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : 2 * n + (k1 : 𝕜) + 4 ≠ 0 := fun h => H10 (by linear_combination h)
  have hn3 : c * g * (n + (k1 : 𝕜) / 2 + 2) ≠ 0 := by
    rw [show c * g * (n + (k1 : 𝕜) / 2 + 2) = (1 / 2) * c * g * (2
        * n + (k1 : 𝕜) + 4) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H9)) (H6)) (hn2)
  refine ⟨⟨⟨hp7.1, H12⟩, H13⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : n + (k1 : 𝕜) / 2 + 2 ≠ 0 := by
    rw [show n + (k1 : 𝕜) / 2 + 2 = (1 / 2) * (2 * n + (k1 : 𝕜) + 4) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + (k1 : 𝕜) / 2 + 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule36_nondegenerate_fractional_real : listRule36_nondegenerate.HoldsF .real :=
    listRule36_nondegenerate_reduction Laws.real

theorem listRule36_nondegenerate_fractional_complex : listRule36_nondegenerate.HoldsF .complex :=
    listRule36_nondegenerate_reduction Laws.complex

/-- `listRule37` where the denominators of the result are not zero. -/
def listRule37_nondegenerate : CRule := {listRule37 with
  id := listRule37.id ++ "_nondegenerate"
  conditions := listRule37.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.int 2)
      (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 4)) (.int 0)]}

theorem listRule37_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule37_nondegenerate.conditions listRule37_nondegenerate.body
        listRule37_nondegenerate.result listRule37_nondegenerate.integrals := by
  refine L.reduction (derivative% listRule37_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule37_nondegenerate, listRule37, List.cons_append, List.nil_append, Conds,
    CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, Ho1, hq2, -, ⟨k1, hi1⟩, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = (2 - (k1 : 𝕜)) / 2 := by linear_combination hq2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 2) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1
      * 2 + -1) (r := P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 1) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * (d + e * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : 2 * n + (k1 : 𝕜) + 4 ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : c * g * (n + (k1 : 𝕜) / 2 + 2) ≠ 0 := by
    rw [show c * g * (n + (k1 : 𝕜) / 2 + 2) = (1 / 2) * c * g * (2
        * n + (k1 : 𝕜) + 4) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (H5)) (hn2)
  have hn4 : g * (n + (k1 : 𝕜) / 2 + 2) ≠ 0 := by
    rw [show g * (n + (k1 : 𝕜) / 2 + 2) = (1 / 2) * g * (2
        * n + (k1 : 𝕜) + 4) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn2)
  refine ⟨⟨⟨hp7.1, H11⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : n + (k1 : 𝕜) / 2 + 2 ≠ 0 := by
    rw [show n + (k1 : 𝕜) / 2 + 2 = (1 / 2) * (2 * n + (k1 : 𝕜) + 4) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + (k1 : 𝕜) / 2 + 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule37_nondegenerate_fractional_real : listRule37_nondegenerate.HoldsF .real :=
    listRule37_nondegenerate_reduction Laws.real

theorem listRule37_nondegenerate_fractional_complex : listRule37_nondegenerate.HoldsF .complex :=
    listRule37_nondegenerate_reduction Laws.complex

end

end OSR.Rubi.S1_2_1_4List

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_1_4List.listRule49_fractional_complex : OSR.Rubi.S1_2_1_4List.listRule49.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule49, OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_4List.listRule49_fractional_real : OSR.Rubi.S1_2_1_4List.listRule49.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule49, OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_4List.listRule50_fractional_complex : OSR.Rubi.S1_2_1_4List.listRule50.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule50, OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_4List.listRule50_fractional_real : OSR.Rubi.S1_2_1_4List.listRule50.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule50, OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_4List

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule39_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule39.conditions listRule39.body listRule39.result listRule39.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule39, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, ⟨k1, hi1⟩, ⟨k2, rfl⟩, -, ⟨k3, rfl⟩, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := f + g * x) (e := (k3 : 𝕜)) (r := (f + g
      * x) ^ k3) k3 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k1 + 1) H10 (by push_cast; ring)
  have hn2 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e
        * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H3 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) ^ k1 = c ^ k1 * (-d + e * x) ^ k1 * (d + e
      * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * (-d + e * x) * (d + e * x)
        * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1]
  have hp3 := L.half_pow (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2
      * (c ^ k1 * (-d + e * x) ^ k1 * (d + e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹)) k1 H10
      (by ring) (by rw [hb1])
  have hz2 : c ^ (k1 + 1) = c ^ k1
      * c := zpow_shift (n := k1) H6 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz3 : (-d + e * x) ^ (k1 + 1) = (-d + e * x) ^ k1 * (-d + e
      * x) := zpow_shift (n := k1) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz4 : (d + e * x) ^ (k1 + 1) = (d + e * x) ^ k1 * (d + e
      * x) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz5 : e ^ (-(2 * k1) - 2) = ((e ^ k1) ^ 2)⁻¹
      * (e ^ 2)⁻¹ := zpow_shift (n := k1) H3 (-2) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat])
  have hp4 := L.int_pow (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := (k1 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := c ^ k1 * c * ((-d + e * x) ^ k1 * (-d + e * x)) * ((d + e * x) ^ k1 * (d + e
      * x)) * (((e ^ k1) ^ 2)⁻¹ * (e ^ 2)⁻¹)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * (-d + e * x) * (d + e * x)
          * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * (k1 + 1) = -(2 * k1) - 2 by ring, hz2, hz3, hz4, hz5])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨hp1.1, hp2.1⟩, hp4.1⟩, ?_⟩
  have hx1 : (d + e * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H8))
  have hx2 : (f + g * x) ^ k3 ≠ 0 := (zpow_ne_zero k3 (L.pow.ne_zero _ _ H9))
  have hx3 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  have hx4 : (-d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx5 : (d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx6 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx7 : I.root (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
  have hs1 : e ^ 2 * I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 ^ 2 = c * (-d + e * x) * (d + e
      * x) := by
    rw [L.root_sq _ hr1]; field_simp; ring
  have hn4 : (-d ^ 2 + e ^ 2 * x ^ 2) ≠ 0 := by
    rw [show (-d ^ 2 + e ^ 2 * x ^ 2) = (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (hn2) ((L.pow.ne_zero _ _ H8))
  have hd1 : (-d ^ 2 + e ^ 2 * x ^ 2) ≠ 0 := hn4
  generalize (d + e * x) ^ k2 = X1 at *
  generalize (f + g * x) ^ k3 = X2 at *
  generalize I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize (-d + e * x) ^ k1 = X5 at *
  generalize (d + e * x) ^ k1 = X6 at *
  generalize e ^ k1 = X7 at *
  obtain rfl : c = e ^ 2 * X3 ^ 2 / (-d ^ 2 + e ^ 2
      * x ^ 2) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H6).1
  field_simp
  ring

theorem listRule39_fractional_real : listRule39.HoldsF .real := listRule39_linear Laws.real

theorem listRule39_fractional_complex : listRule39.HoldsF .complex := listRule39_linear Laws.complex

theorem listRule44_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule44.conditions listRule44.body listRule44.result listRule44.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule44, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, -, Hg1, Hg2, -, -, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hs_1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x)
      * (d + e * x) := by field_simp; ring
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(c * d) / e ^ 2) ∧ I.lt 0 d) := by
    refine Or.inr ⟨?_, ?_⟩
    · rw [show -(c * d) / e ^ 2 = (-(c * d ^ 2) / e ^ 2) * d⁻¹ by (field_simp)]
      exact (L.lt_mul _ _ Hg1 (L.lt_inv _ Hg2))
    · exact Hg2
  have hj1 := L.conj (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) (d + e * x) (-(c
      * d) / e ^ 2) d p hc_1 (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H9)
  have hp1 : P.powDefined (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p ∧ P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) p = P.pow (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) p * P.pow (d + e * x) p :=
      ⟨H9, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H9)]⟩
  have hp2 := L.shift₂ (v := d + e * x) (e := m + p) (r := P.pow (d + e * x) m * P.pow (d + e
      * x) p) 1 1 0 H7 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp2.1, H8⟩, ⟨(L.root_of_pos _ Hg2).2, H2⟩, hj1d.1⟩, ?_⟩
  ring

theorem listRule44_fractional_real : listRule44.HoldsF .real := listRule44_linear NearLaws.real

theorem listRule44_fractional_complex : listRule44.HoldsF .complex := listRule44_linear NearLaws.complex

end

end OSR.Rubi.S1_2_1_4List
