module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_4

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.4 #24 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule24_fractional_counterexample_real : ¬rule24.HoldsF .real := by
  show ¬rule24.HoldsF .real
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule24 h (by simp [rule24, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [rule24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule24, h0, h0.ne', pow_pos h0 2])
  real_defined [rule24] at hΦ

/-- 1.1.1.4 #25 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule25_fractional_counterexample_real : ¬rule25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule25 h (by simp [rule25, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [rule25])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule25, h0, h0.ne', pow_pos h0 2])
  real_defined [rule25] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #1: rewriting as the same integral. -/
theorem r1114c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule1_fractional_real : rule1.HoldsF .real :=
  r1114c1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  r1114c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #7: rewriting as the same integral. -/
theorem r1114c7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions
      rule7.body rule7.result
      rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule7_fractional_real : rule7.HoldsF .real :=
  r1114c7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule7_fractional_complex : rule7.HoldsF .complex :=
  r1114c7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1114c4` with the conditions `b ≠ 0`, `b c - a d ≠ 0`, `m + 1 ≠ 0` and `m + 2 ≠ 0`. -/
def rule4_nondegenerate : CRule :=
  { rule4 with
    id := rule4.id ++ "_nondegenerate"
    conditions := [.or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)),
    .or (.gt (.int (-2)) (.var "m")) (.ge (.var "n") (.int (-2)))] ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "d")))) (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.app2 .add (.var "m")
      (.int 2)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.4 #4: raising `m` by 2. -/
theorem r1114c4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule4_nondegenerate.conditions
      rule4_nondegenerate.body
        rule4_nondegenerate.result
      rule4_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule4_nondegenerate, rule4, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬(b * c + -(a * d)) ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).mul_const _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (a + b * t) (m + 2) = P.pow (a + b * t) m * (a + b * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) (m + 2) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  generalize hw3 : m + 2 = w3 at *
  generalize hw4 : (b * c + -(a * d)) ^ 2 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
  r1114c4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF .complex :=
  r1114c4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1114c6` with the conditions `b ≠ 0` and `d ≠ 0`. -/
def rule6_nondegenerate : CRule :=
  { rule6 with
    id := rule6.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)] ++ [.ne (.var "b") (.int 0), .ne (.var
      "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.4 #6: rewriting as another integral. -/
theorem r1114c6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body
        rule6_nondegenerate.result
      rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, rule6, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).add_const _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : m + n + 2 = w1 at *
  generalize hw2 : m + n + 3 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  r1114c6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  r1114c6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1114c9` with the conditions `b ≠ 0` and `b e - a f ≠ 0`. -/
def rule9_nondegenerate : CRule :=
  { Toolkit.r1114c9 with
    id := Toolkit.r1114c9.id ++ "_nondegenerate"
    conditions := Toolkit.r1114c9.conditions ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #9: raising `m` by 1 and lowering `n` by 1. -/
theorem r1114c9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body
        rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, Toolkit.r1114c9, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, ho1, hi1, hi2, hi3, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize P.pow (a + b * t) m = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * e + -(a * f) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  r1114c9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  r1114c9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1114c11` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def rule11_nondegenerate : CRule :=
  { Toolkit.r1114c11 with
    id := Toolkit.r1114c11.id ++ "_nondegenerate"
    conditions := Toolkit.r1114c11.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #11: raising `m` by 1. -/
theorem r1114c11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions
      rule11_nondegenerate.body
        rule11_nondegenerate.result
      rule11_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule11_nondegenerate, Toolkit.r1114c11, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hi1, hi2, hi3, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : b * e + -(a * f) = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2 hz3
  grind

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real :=
  r1114c11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF .complex
  :=
  r1114c11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1114c13` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rule13_nondegenerate : CRule :=
  { Toolkit.r1114c13 with
    id := Toolkit.r1114c13.id ++ "_nondegenerate"
    conditions := Toolkit.r1114c13.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #13: lowering `m` by 1. -/
theorem r1114c13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body
        rule13_nondegenerate.result
      rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, Toolkit.r1114c13, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, hn1, hi1, hi2, hi3, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a + b * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real :=
  r1114c13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF .complex
  :=
  r1114c13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1114c10` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def rule10_nondegenerate : CRule :=
  { rule10 with
    id := rule10.id ++ "_nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #10: raising `m` by 1. -/
theorem r1114c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions
      rule10_nondegenerate.body
        rule10_nondegenerate.result
      rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, rule10, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : b * e + -(a * f) = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2 hz3
  grind

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  r1114c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex
  :=
  r1114c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1114c12` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rule12_nondegenerate : CRule :=
  { rule12 with
    id := rule12.id ++ "_nondegenerate"
    conditions := [.gt (.var "m") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
    .int (.var "m")] ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #12: lowering `m` by 1. -/
theorem r1114c12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule12_nondegenerate.conditions
      rule12_nondegenerate.body
        rule12_nondegenerate.result
      rule12_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule12_nondegenerate, rule12, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, hn1, hi1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a + b * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rule12_nondegenerate_fractional_real : rule12_nondegenerate.HoldsF .real :=
  r1114c12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule12_nondegenerate_fractional_complex : rule12_nondegenerate.HoldsF .complex
  :=
  r1114c12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1114c17` with the condition `b ≠ 0`. -/
def rule17_nondegenerate : CRule :=
  { rule17 with
    id := rule17.id ++ "_nondegenerate"
    conditions := [] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #17: splitting into two integrals. -/
theorem r1114c17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body
        rule17_nondegenerate.result
      rule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerate, rule17, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize P.pow (c + d * t) n = W1 at *
  generalize P.pow (e + f * t) p = W2 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hz3 : a + b * t = z3 at *
  field_simp
  subst hz1 hz2 hz3
  grind

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF .real :=
  r1114c17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule17_nondegenerate_fractional_complex : rule17_nondegenerate.HoldsF .complex
  :=
  r1114c17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_1_1_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_1_4.rule13_fractional_complex : OSR.Rubi.S1_1_1_4.rule13.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_4.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_4.rule13, OSR.Rubi.S1_1_1_4.rule13_nondegenerate, OSR.Toolkit.r1114c13]) (by simp)
    OSR.Rubi.S1_1_1_4.rule13_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_4.rule13_fractional_real : OSR.Rubi.S1_1_1_4.rule13.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_4.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_4.rule13, OSR.Rubi.S1_1_1_4.rule13_nondegenerate, OSR.Toolkit.r1114c13]) (by simp)
    OSR.Rubi.S1_1_1_4.rule13_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule18_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : I.root (a + b * x) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (c + d
      * x) 2 * I.root (e + f * x) 2) * h)
  have hn2 : I.root (c + d * x) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (a + b
      * x) 2 * I.root (e + f * x) 2) * h)
  have hn3 : I.root (a + b * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 = I.root (a + b * x) 2 * I.root (c + d
        * x) 2 by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨⟨H9, ⟨H7, H8⟩, hn3⟩, ⟨⟨H7, H8⟩, H9⟩, H10⟩, ⟨H6, H6⟩, ?_⟩
  have hn4 : I.root (e + f * x) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (a + b
      * x) 2 * I.root (c + d * x) 2) * h)
  have hs1 := L.root_sq _ H9
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_linear Laws.real

theorem rule18_fractional_complex : rule18.HoldsF .complex := rule18_linear Laws.complex

theorem rule19_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨hp1.1, H9⟩, H10⟩, ⟨H8, H9⟩, H10⟩, ⟨H1, H1⟩, ?_⟩
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize P.pow (e + f * x) p = X3 at *
  field_simp
  ring

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_linear Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_linear Laws.complex

/-- Rubi 4.17.3.0 1.1.1.4 #15, with c f - d e ≠ 0. -/
def rule15_nondegenerate : CRule where
  id := "integration.release4173_1_1_1_4_r15_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")))) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))))]
  independent := ["a", "b", "m", "c", "d", "n", "g", "h", "e", "f"]
  conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
    .gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]
  priority := 200272
  description := "Rubi 4.17.3.0 1.1.1.4 #15"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#15"

theorem rule15_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions rule15_nondegenerate.body rule15_nondegenerate.result rule15_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule15_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "g" = g, env "h" = h, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : c * f - d * e ≠ 0 := fun h => H7 (by linear_combination h)
  have hp1 := L.int_pow (v := c * f + -1 * d * e) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c
      * f - d * e) ^ k1) k1 (H7)
      (by ring) (by
      rw [show c * f + -1 * d * e = (c * f - d * e) by ring, ])
  have hz1 : f ^ (k1 + 1) = f ^ k1
      * f := zpow_shift (n := k1) H6 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := f) (e := -n + (k1 : 𝕜) - 1 + n + 2) (r := f ^ k1 * f) (k1 + 1) (H6)
      (by push_cast; ring) (hz1)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (c + d * x) ^ k1) (-1) k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H8, hp3.1, mul_ne_zero (mul_ne_zero (inv_ne_zero ((L.pow_ne H9))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H9)))) (H10)⟩, ⟨H8, hp3.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H9))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H9)))⟩, ⟨⟨hp2.1, hp4.1⟩, hp1.1⟩, H10⟩, ⟨⟨hp1.1, hp2.1, mul_ne_zero ((zpow_ne_zero k1 H6)) (H6)⟩, hp2.1, mul_ne_zero ((zpow_ne_zero k1 H6)) (H6)⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H9)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 1) = X2 at *
  generalize (c * f - d * e) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real := rule15_nondegenerate_linear Laws.real

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF .complex := rule15_nondegenerate_linear Laws.complex

/-- Integrate the release rule as printed under its source conditions., with b c - a d ≠ 0. -/
def rule16_nondegenerate : CRule where
  id := "integration.release4173_1_1_1_4_r16_nondegenerate"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:16"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p"]
  priority := 174
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem rule16_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16_nondegenerate.conditions rule16_nondegenerate.body rule16_nondegenerate.result rule16_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule16_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : a + b * x ≠ 0 := fun h => H8 (by linear_combination (c + d * x) * h)
  have hn2 : a + b * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * x ≠ 0 := fun h => H8 (by linear_combination (a + b * x) * h)
  have hn4 : c + d * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨H7, hn2⟩, H7, hn4⟩, ⟨H6, H6⟩, ?_⟩
  generalize P.pow (e + f * x) p = X1 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF .real := rule16_nondegenerate_linear Laws.real

theorem rule16_nondegenerate_fractional_complex : rule16_nondegenerate.HoldsF .complex := rule16_nondegenerate_linear Laws.complex

theorem rule23_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule23, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "e" = e, env "f" = f, env "g" = g, env "h" = h₀, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hr1 : c + d * x ≠ 0 := L.radicand_linear (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, _⟩, H, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hr2 : e + f * x ≠ 0 := L.radicand_linear (a := e) (b := f) (f := fun y => e + f * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hr3 : g + h₀ * x ≠ 0 := L.radicand_linear (a := g) (b := h₀) (f := fun y => g + h₀ * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H2
  have hn1 : a + b * x ≠ 0 := fun h => H8 (by linear_combination I.root (c + d * x) 2 * h)
  have hn2 : (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (a + b
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne H7 hr1)) ((L.root_ne H5 hr2))) ((L.root_ne H6 hr3))) (hn1)
  have hn3 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H7 hr1)) ((L.root_ne H5 hr2))) ((L.root_ne H6 hr3))
  refine ⟨⟨⟨⟨⟨H7, H5⟩, H6⟩, hn2⟩, ⟨⟨H7, H5⟩, H6⟩, hn3⟩, ⟨pow_ne_zero _ (H3), pow_ne_zero _ (H3)⟩,
      ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H7 hr1)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H5 hr2)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H6 hr3)
  have hn4 : a + b * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize I.root (e + f * x) 2 = X1 at *
  generalize I.root (g + h₀ * x) 2 = X2 at *
  generalize I.root (c + d * x) 2 = X3 at *
  obtain rfl : e = -(f * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : g = -(h₀ * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : a + b * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule23_fractional_real : rule23.HoldsF .real := rule23_linear NearLaws.real

theorem rule23_fractional_complex : rule23.HoldsF .complex := rule23_linear NearLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule2` where the denominators of the result are not zero. -/
def rule2_nondegenerate : CRule := {rule2 with
  id := rule2.id ++ "_nondegenerate"
  conditions := rule2.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rule2_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
        rule2_nondegenerate.result rule2_nondegenerate.integrals := by
  refine L.reduction (derivative% rule2_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2_nondegenerate, rule2, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - 2 := by linear_combination hq1
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - 2) + 1) (r := P.pow (a + b * x) (-n - 2)
      * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := (-n - 2) + 1 + -1) (r := P.pow (a + b
      * x) (-n - 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : b ^ 2 * d * (b * c + -1 * a * d) * ((-n - 2) + 1) ≠ 0 := by
    rw [show b ^ 2 * d * (b * c + -1 * a * d) * ((-n - 2) + 1) = (n + 1) * d * b ^ 2 * (a * d - b
        * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H4)) (pow_ne_zero _ H2)) (hn2)
  refine ⟨⟨hp1.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, mul_ne_zero (pow_ne_zero _ (H2)) (H4)⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : (-n - 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - 2) = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : (-n - 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
    rule2_nondegenerate_reduction Laws.real

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
    rule2_nondegenerate_reduction Laws.complex

/-- `rule3` where the denominators of the result are not zero. -/
def rule3_nondegenerate : CRule := {rule3 with
  id := rule3.id ++ "_nondegenerate"
  conditions := rule3.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rule3_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
        rule3_nondegenerate.result rule3_nondegenerate.integrals := by
  refine L.reduction (derivative% rule3_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3_nondegenerate, rule3, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : a * d - b * c ≠ 0 := fun h => H6 (by linear_combination h)
  have hn4 : b * d * (b * c + -1 * a * d) ^ 2 * (m + 1) * (n + 1) ≠ 0 := by
    rw [show b * d * (b * c + -1 * a * d) ^ 2 * (m + 1) * (n + 1) = (m + 1) * (n + 1) * b * d
        * (a * d - b * c) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn2)) (H1)) (H2))
        (pow_ne_zero _ hn3)
  refine ⟨⟨hp1.1, hp2.1⟩, ⟨⟨⟨hn4, hp1.1⟩, hp2.1⟩, hn4⟩, ?_⟩
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn6 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : n + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
    rule3_nondegenerate_reduction Laws.real .real

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
    rule3_nondegenerate_reduction Laws.complex .complex

/-- `rule5` where the denominators of the result are not zero. -/
def rule5_nondegenerate : CRule := {rule5 with
  id := rule5.id ++ "_nondegenerate"
  conditions := rule5.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rule5_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
        rule5_nondegenerate.result rule5_nondegenerate.integrals := by
  refine L.reduction (derivative% rule5_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5_nondegenerate, rule5, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H10 (by linear_combination h)
  have hn3 : b ^ 2 * d * (b * c + -1 * a * d) * (m + 1) * (m + n + 3) ≠ 0 := by
    rw [show b ^ 2 * d * (b * c + -1 * a * d) * (m + 1) * (m + n + 3) = (-1) * (m + 1)
        * (m + n + 3) * d * b ^ 2 * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H2)) (H5)) (pow_ne_zero _ H3)) (hn2)
  refine ⟨⟨hp1.1, H12⟩, ⟨⟨⟨hn3, hp1.1⟩, hp2.1⟩, hn3⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + n + 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
    rule5_nondegenerate_reduction Laws.real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
    rule5_nondegenerate_reduction Laws.complex

/-- `rule8` where the denominators of the result are not zero. -/
def rule8_nondegenerate : CRule := {rule8 with
  id := rule8.id ++ "_nondegenerate"
  conditions := rule8.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)]}

theorem rule8_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions rule8_nondegenerate.body
        rule8_nondegenerate.result rule8_nondegenerate.integrals := by
  refine L.reduction (derivative% rule8_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8_nondegenerate, rule8, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h₀ at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hz1 : (a + b * x) ^ (k1 + 1) = (a + b * x) ^ k1 * (a + b
      * x) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := a + b * x) (e := (k1 : 𝕜) + 1) (r := (a + b * x) ^ k1 * (a + b
      * x)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + b * x) (e := (k1 : 𝕜) + 1 + -1) (r := (a + b
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by ring) (rfl)
  have hp5 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : b * (b * e + -1 * a * f) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (b * e + -1 * a * f) * ((k1 : 𝕜) + 1) = (-1) * ((k1 : 𝕜) + 1) * b * (a * f - b
        * e) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H1)) (hn2)
  refine ⟨⟨⟨hp2.1, hp7.1⟩, H9⟩, ⟨⟨⟨⟨hp2.1, H8⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize (a + b * x) ^ k1 = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : b * e + -1 * a * f = D2 at *
  generalize eD3 : (k1 : 𝕜) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
    rule8_nondegenerate_reduction Laws.real .real

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
    rule8_nondegenerate_reduction Laws.complex .complex

/-- `rule14` where the denominators of the result are not zero. -/
def rule14_nondegenerate : CRule := {rule14 with
  id := rule14.id ++ "_nondegenerate"
  conditions := rule14.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.var "e"))) (.int 0)]}

theorem rule14_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions rule14_nondegenerate.body
        rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  refine L.reduction (derivative% rule14_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14_nondegenerate, rule14, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : m = -n - p + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2) * (a + b * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2)) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H10 (by linear_combination h)
  have hn3 : n + p - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn4 : (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) = (-1)
        * (a * d - b * c) * (a * f - b * e) * (n + p - (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨⟨hp1.1, H12⟩, H13⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hn5 : -n - p + (k1 : 𝕜) - 2 + 1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn6 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn7 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p + (k1 : 𝕜) - 2) = X3 at *
  generalize eD1 : -n - p + (k1 : 𝕜) - 2 + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
    rule14_nondegenerate_reduction Laws.real

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF .complex :=
    rule14_nondegenerate_reduction Laws.complex

theorem rule20_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.reduction_near (derivative% rule20) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) hn7
          (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H6 hn3)) ((L.root_ne H7 hn6))) ((L.root_ne H8 hn9))
  have hn11 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn12 : b * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show b * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * b * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn11)
  have hn13 : 2 * b * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * b * ((k1 : 𝕜) / 2 + 1) = b * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (H1) (hn11)
  refine ⟨⟨hp1.1, ⟨⟨H6, H7⟩, H8⟩, hn10⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, H8⟩, hn12⟩, hn13⟩, ⟨fun _ => hn3,
      fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H6 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H7 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H8 hn9)
  have hn14 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn11)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize P.pow (a + b * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : (k1 : 𝕜) / 2 + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule20_fractional_real : rule20.HoldsF .real := rule20_reduction Laws.real .real .real

theorem rule20_fractional_complex : rule20.HoldsF .complex :=
    rule20_reduction Laws.complex .complex .complex

theorem rule22_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.reduction_near (derivative% rule22) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "e" = e, env "f" = f, env "g" = g,
      env "h" = h₀, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : e + f * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : g + h₀ * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H9) ((L.root_ne H6 hn3))) ((L.root_ne H7 hn6))
  have hn8 : (k1 : 𝕜) + 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn9 : d * (2 * ((k1 : 𝕜) / 2) + 3) ≠ 0 := by
    rw [show d * (2 * ((k1 : 𝕜) / 2) + 3) = d * ((k1 : 𝕜) + 3) by (field_simp)]
    exact mul_ne_zero (H4) (hn8)
  have hn10 := L.of_root_ne H8 H9
  have hn11 : c + d * x ≠ 0 := fun h => hn10 (by linear_combination h)
  refine ⟨⟨hp2.1, ⟨⟨H8, H6⟩, H7⟩, hn7⟩, ⟨⟨⟨⟨⟨⟨H5, H8⟩, H6⟩, H7⟩, hn9⟩, hn9⟩, ⟨fun _ => hn11,
      fun _ => hn3⟩, fun _ => hn6⟩, ?_⟩
  have hx1 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H6 hn3)
  have hx2 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H7 hn6)
  have hx3 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn12 : 2 * ((k1 : 𝕜) / 2) + 3 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize P.pow (a + b * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (e + f * x) 2 = X2 at *
  generalize I.root (g + h₀ * x) 2 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  obtain rfl : e = -(f * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : g = -(h₀ * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X4 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(f * x) + X2 ^ 2) + f * x = D3 at *
  generalize eD4 : (-(h₀ * x) + X3 ^ 2) + h₀ * x = D4 at *
  generalize eD5 : 2 * ((k1 : 𝕜) / 2) + 3 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rule22_fractional_real : rule22.HoldsF .real := rule22_reduction Laws.real .real .real

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
    rule22_reduction Laws.complex .complex .complex

end

end OSR.Rubi.S1_1_1_4
