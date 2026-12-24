module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_3.Lemmas
public import OSR.Rubi.C1.S1_1_1_3.RuleLemmas
public import OSR.Rubi.C1.S1_1_1_3.Proofs5_2
public import OSR.Rubi.C1.S1_1_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_3

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem rule29_split_real : rule29_split.Holds .real :=
  split_holds Calc.real Interp.real_lt_rat rule29_split.conditions (.tail _ (.head _))

theorem rule29_split_complex : rule29_split.Holds .complex :=
  split_holds Calc.complex Interp.complex_lt_rat rule29_split.conditions (.tail _ (.head _))

theorem rule31_split_real : rule31_split.Holds .real :=
  split_holds Calc.real Interp.real_lt_rat rule31_split.conditions (.tail _ (.head _))

theorem rule31_split_complex : rule31_split.Holds .complex :=
  split_holds Calc.complex Interp.complex_lt_rat rule31_split.conditions (.tail _ (.head _))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem rule27_transfer_real : rule27_transfer.Holds .real :=
  middle Calc.real Interp.real_lt_rat
    rule27_transfer.conditions 0 (by decide) (.tail _ (.head _)) (by simp [rule27_transfer])

theorem rule27_transfer_complex : rule27_transfer.Holds .complex :=
  middle Calc.complex Interp.complex_lt_rat
    rule27_transfer.conditions 0 (by decide) (.tail _ (.head _)) (by simp [rule27_transfer])

end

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `r1113c30` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rule30_nondegenerate : CRule :=
  { rule30 with
    id := rule30.id ++ "_nondegenerate"
    conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .int (.var "m")] ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #30: lowering `m` by 2. -/
theorem r1113c30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body
        rule30_nondegenerate.result
      rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, rule30, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hd4.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + (-2)) = W2 at *
  generalize P.pow (c + d * t) (n + 1) = W3 at *
  generalize P.pow (e + f * t) (p + 1) = W4 at *
  generalize P.pow (a + b * t) m = W5 at *
  generalize P.pow (c + d * t) n = W6 at *
  generalize P.pow (e + f * t) p = W7 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real :=
  r1113c30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF .complex
  :=
  r1113c30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1113c33` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def rule33_nondegenerate : CRule :=
  { rule33 with
    id := rule33.id ++ "_nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (.int (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "p")))) (.int (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "p")))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3)))] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #33: raising `m` by 1. -/
theorem r1113c33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions
      rule33_nondegenerate.body
        rule33_nondegenerate.result
      rule33_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule33_nondegenerate, rule33, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, hl1, -, -, -, -, hn1, hn2⟩ := hcs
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

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real :=
  r1113c33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF .complex
  :=
  r1113c33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1113c28` with the conditions `b ≠ 0` and `b e - a f ≠ 0`. -/
def rule28_nondegenerate : CRule :=
  { rule28 with
    id := rule28.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 1),
    .or (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m"))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m"))) (.int (.app2 .add (.var "m") (.var "n"))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.app2 .add (.var "m") (.var "n"))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.var "m"))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.var "m"))) (.int (.app2 .add (.var "m") (.var "n"))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.app2 .add (.var "m") (.var "n"))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (.int (.app2 .add (.var "m") (.var "n"))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.app2 .add (.var "m") (.var "n")))] ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #28: raising `m` by 1 and lowering `n` by 2. -/
theorem r1113c28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions
      rule28_nondegenerate.body
        rule28_nondegenerate.result
      rule28_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule28_nondegenerate, rule28, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hl2, -, -, -, -, -, -, -, -, -, -, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hd4.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + (-2)) = P.pow (c + d * t) n / (c + d * t) ^ 2 := by
    rw [K.pow_shift hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + (-2)) = W2 at *
  generalize P.pow (a + b * t) (m + 1) = W3 at *
  generalize P.pow (e + f * t) (p + 1) = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (a + b * t) m = W6 at *
  generalize P.pow (e + f * t) p = W7 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * e + -(a * f) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real :=
  r1113c28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF .complex
  :=
  r1113c28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1113c32` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rule32_nondegenerate : CRule :=
  { Toolkit.r1113c32 with
    id := Toolkit.r1113c32.id ++ "_nondegenerate"
    conditions := Toolkit.r1113c32.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #32: lowering `m` by 2. -/
theorem r1113c32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions
      rule32_nondegenerate.body
        rule32_nondegenerate.result
      rule32_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule32_nondegenerate, Toolkit.r1113c32, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hi2, hi3, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hd4.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + (-2)) = W2 at *
  generalize P.pow (c + d * t) (n + 1) = W3 at *
  generalize P.pow (e + f * t) (p + 1) = W4 at *
  generalize P.pow (a + b * t) m = W5 at *
  generalize P.pow (c + d * t) n = W6 at *
  generalize P.pow (e + f * t) p = W7 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real :=
  r1113c32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex
  :=
  r1113c32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1113c34` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def rule34_nondegenerate : CRule :=
  { Toolkit.r1113c34 with
    id := Toolkit.r1113c34.id ++ "_nondegenerate"
    conditions := Toolkit.r1113c34.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #34: raising `m` by 1. -/
theorem r1113c34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions
      rule34_nondegenerate.body
        rule34_nondegenerate.result
      rule34_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule34_nondegenerate, Toolkit.r1113c34, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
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

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real :=
  r1113c34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex
  :=
  r1113c34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.decrement _root_.OSR.Toolkit.Statements.linearParts_affine _root_.OSR.Toolkit.Statements.raised
  _root_.OSR.Toolkit.Statements.linearParts_pair _root_.OSR.Toolkit.Statements.inverse _root_.OSR.Toolkit.Statements.primitive _root_.OSR.Toolkit.Statements.slope
  _root_.OSR.Toolkit.Statements.linearParts_residual _root_.OSR.Toolkit.Statements.linearParts_coeff _root_.OSR.Rubi.S1_1_1_3.listRule30_parts _root_.OSR.Toolkit.Statements.linearSplit_rest
  _root_.OSR.Toolkit.Statements.result _root_.OSR.Toolkit.Statements.residuals _root_.OSR.Toolkit.Statements.three _root_.OSR.Toolkit.Statements.lowerMiddle
  _root_.OSR.Rubi.S1_1_1_3.lowerFirst _root_.OSR.Toolkit.Statements.numerator
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #29: one factor `c + d x` is distributed. -/
theorem release4173_1113r29Split_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  :
    AntiderivRecHoldsF I P "x" rule29_split.conditions
      rule29_split.body
      rule29_split.result rule29_split.integrals :=
        by
  intro env hcs t hF
  simp [rule29_split, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul c).add (h2.const_mul d) using 1
  rw [K.pow_eq (-1) hC0 (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_one]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rule29_split_fractional_real : rule29_split.HoldsF .real :=
  release4173_1113r29Split_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule29_split_fractional_complex : rule29_split.HoldsF
  .complex :=
  release4173_1113r29Split_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #31: one factor `c + d x` is distributed. -/
theorem release4173_1113r31Split_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  :
    AntiderivRecHoldsF I P "x" rule31_split.conditions
      rule31_split.body
      rule31_split.result rule31_split.integrals :=
        by
  intro env hcs t hF
  simp [rule31_split, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul c).add (h2.const_mul d) using 1
  rw [K.pow_eq (-1) hC0 (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_one]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rule31_split_fractional_real : rule31_split.HoldsF .real :=
  release4173_1113r31Split_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule31_split_fractional_complex : rule31_split.HoldsF
  .complex :=
  release4173_1113r31Split_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #27: `c + d x = (c - a d / b) + (d / b) (a + b x)`. -/
theorem release4173_1113r27Transfer_holdsF (I : Interp 𝕜) (P : PowerExt I)
  (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule27_transfer.conditions
      rule27_transfer.body
      rule27_transfer.result
        rule27_transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rule27_transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [rule27_transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c - a * (d * b⁻¹))).add (h2.const_mul (d * b⁻¹)) using 1
  rw [K.pow_eq (1) hA0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-1) hC0
    (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rule27_transfer_fractional_real : rule27_transfer.HoldsF
  .real :=
  release4173_1113r27Transfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem
  rule27_transfer_fractional_complex : rule27_transfer.HoldsF
  .complex :=
  release4173_1113r27Transfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule26` where the denominators of the result are not zero. -/
def rule26_nondegenerate : CRule := {rule26 with
  id := rule26.id ++ "_nondegenerate"
  conditions := rule26.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.var "e"))) (.int 0), .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)]}

theorem rule26_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26_nondegenerate.conditions rule26_nondegenerate.body
        rule26_nondegenerate.result rule26_nondegenerate.integrals := by
  refine L.reduction (derivative% rule26_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26_nondegenerate, rule26, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - p - 3 := by linear_combination hq1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1) (r := P.pow (a + b
      * x) (-n - p - 3) * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1 + -1) (r := P.pow (a + b
      * x) (-n - p - 3)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : ((-n - p - 3) + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show ((-n - p - 3) + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) = (-1) * (a * d - b
        * c) * (a * f - b * e) * (n + p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H9)
  refine ⟨⟨⟨hp1.1, H11⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : (-n - p - 3) + 1 ≠ 0 := fun h => H9 (by linear_combination -h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p - 3) = X3 at *
  generalize eD1 : (-n - p - 3) + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule26_nondegenerate_fractional_real : rule26_nondegenerate.HoldsF .real :=
    rule26_nondegenerate_reduction Laws.real

theorem rule26_nondegenerate_fractional_complex : rule26_nondegenerate.HoldsF .complex :=
    rule26_nondegenerate_reduction Laws.complex

end

end OSR.Rubi.S1_1_1_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_1_3.rule30_complex : OSR.Rubi.S1_1_1_3.rule30.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_1_3.listRule27_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_1_3.rule30, OSR.Rubi.S1_1_1_3.listRule27_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h2 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_1_3.listRule27_nondegenerate_complex

theorem OSR.Rubi.S1_1_1_3.rule30_fractional_complex : OSR.Rubi.S1_1_1_3.rule30.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_3.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.rule30, OSR.Rubi.S1_1_1_3.rule30_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_3.rule30_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_3.rule30_fractional_real : OSR.Rubi.S1_1_1_3.rule30.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_3.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.rule30, OSR.Rubi.S1_1_1_3.rule30_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_3.rule30_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_1_3.rule30_real : OSR.Rubi.S1_1_1_3.rule30.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_1_3.listRule27_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_1_3.rule30, OSR.Rubi.S1_1_1_3.listRule27_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h2 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.rule30])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_1_3.listRule27_nondegenerate_real

theorem OSR.Rubi.S1_1_1_3.rule32_fractional_complex : OSR.Rubi.S1_1_1_3.rule32.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_3.rule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.rule32, OSR.Rubi.S1_1_1_3.rule32_nondegenerate, OSR.Toolkit.r1113c32]) (by simp)
    OSR.Rubi.S1_1_1_3.rule32_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_3.rule32_fractional_real : OSR.Rubi.S1_1_1_3.rule32.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_3.rule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.rule32, OSR.Rubi.S1_1_1_3.rule32_nondegenerate, OSR.Toolkit.r1113c32]) (by simp)
    OSR.Rubi.S1_1_1_3.rule32_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_1_3.listRule27_fractional_complex : OSR.Rubi.S1_1_1_3.listRule27.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_3.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.listRule27, OSR.Rubi.S1_1_1_3.rule30_nondegenerate, OSR.Rubi.S1_1_1_3.rule30]) (by simp)
    OSR.Rubi.S1_1_1_3.rule30_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_3.listRule27_fractional_real : OSR.Rubi.S1_1_1_3.listRule27.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_3.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.listRule27, OSR.Rubi.S1_1_1_3.rule30_nondegenerate, OSR.Rubi.S1_1_1_3.rule30]) (by simp)
    OSR.Rubi.S1_1_1_3.rule30_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_1_3.listRule27_real : OSR.Rubi.S1_1_1_3.listRule27.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_1_3.listRule27_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_1_3.listRule27, OSR.Rubi.S1_1_1_3.listRule27_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h2 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_1_3.listRule27_nondegenerate_real

theorem OSR.Rubi.S1_1_1_3.listRule27_complex : OSR.Rubi.S1_1_1_3.listRule27.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_1_3.listRule27_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_1_3.listRule27, OSR.Rubi.S1_1_1_3.listRule27_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h2 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_1_3.listRule27])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_1_3.listRule27_nondegenerate_complex
