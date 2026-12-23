module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_3_1.Stated
public import OSR.Rubi.C4.S4_1_4_1.Stated
public import OSR.Rubi.C4.S4_1_4_2.Stated
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rubi.C6.S6_7_8.Proofs2
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_3_1

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S6_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S4_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem scalar_4_1_3_1_r17 (a b c d s A B : ℝ)
    (g0 : ¬b * c + -(a * d) = 0)
    (g1 : a ^ 2 + -b ^ 2 = 0)
    (_g2 : ¬c ^ 2 + -d ^ 2 = 0)
    (hw : (0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0)
    : ¬b = 0 ∧ ((0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0) ∧ (0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬√(c + d * s) = 0) ∧ (A + B * s) * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) = (A * b + -(a * B)) * (b)⁻¹ * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) + B * (b)⁻¹ * (√(a + b * s) * (√(c + d * s))⁻¹) := by
  casesm* _ ∧ _
  have hu := Real.sq_sqrt (show 0 ≤ a + b * s by assumption)
  generalize √(a + b * s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c + d * s by assumption)
  generalize √(c + d * s) = v at *
  have hb : b ≠ 0 := by intro h; subst b; simp_all
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rule17_source_real : rule17_source.Holds .real := by
  apply Toolkit.pointwise rule17_source.body (rule17_source.integrals[0]!).2 (rule17_source.integrals[1]!).2 (Toolkit.firstCoeff rule17_source.result) (Toolkit.secondCoeff rule17_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule17_source.conditions[0]! ∈ rule17_source.conditions by simp [rule17_source])
  have g1 := guards _ (show rule17_source.conditions[1]! ∈ rule17_source.conditions by simp [rule17_source])
  have g2 := guards _ (show rule17_source.conditions[2]! ∈ rule17_source.conditions by simp [rule17_source])
  norm_num [rule17_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  exact scalar_4_1_3_1_r17 _ _ _ _ _ _ _ g0 g1 g2 hw

theorem scalar_4_1_3_1_r4 (a b c d s A B : ℝ)
    (g0 : b * c + a * d = 0)
    (g1 : a ^ 2 + -b ^ 2 = 0)
    (hw : (0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0)
    : (¬a = 0 ∧ ¬b = 0) ∧ (¬c = 0 ∧ ¬d = 0) ∧ (0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬√(c + d * s) = 0) ∧ (0 ≤ c + d * s ∧ 0 ≤ a + b * s ∧ ¬√(a + b * s) = 0) ∧ (A + B * s) * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) = (A * b + a * B) * ((b)⁻¹ * ((a)⁻¹ * (1 / 2))) * (√(a + b * s) * (√(c + d * s))⁻¹) + (B * c + A * d) * ((d)⁻¹ * ((c)⁻¹ * (1 / 2))) * (√(c + d * s) * (√(a + b * s))⁻¹) := by
  casesm* _ ∧ _
  have hu := Real.sq_sqrt (show 0 ≤ a + b * s by assumption)
  generalize √(a + b * s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c + d * s by assumption)
  generalize √(c + d * s) = v at *
  have ha : a ≠ 0 := by intro h; subst a; simp_all
  have hb : b ≠ 0 := by intro h; subst b; simp_all
  have hc : c ≠ 0 := by intro h; subst c; simp_all
  have hd : d ≠ 0 := by intro h; subst d; simp_all
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rule4_source_real : rule4_source.Holds .real := by
  apply Toolkit.pointwise rule4_source.body (rule4_source.integrals[0]!).2 (rule4_source.integrals[1]!).2 (Toolkit.firstCoeff rule4_source.result) (Toolkit.secondCoeff rule4_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule4_source.conditions[0]! ∈ rule4_source.conditions by simp [rule4_source])
  have g1 := guards _ (show rule4_source.conditions[1]! ∈ rule4_source.conditions by simp [rule4_source])
  norm_num [rule4_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 hw ⊢
  exact scalar_4_1_3_1_r4 _ _ _ _ _ _ _ g0 g1 hw

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule3_real : rule3.Holds .real := by
  apply Toolkit.replace_one_residual
  intro env h
  norm_num [rule3, Defined, eval, Interp.real] at h ⊢
  exact ⟨h, by ring⟩

theorem rule3_complex : rule3.Holds .complex := by
  apply Toolkit.replace_one_residual
  intro env h
  norm_num [rule3, Defined, eval, Interp.complex] at h ⊢
  exact ⟨h, by ring⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule22_real : rule22.Holds .real := by
  apply Toolkit.holds_of_two_constant_residuals rule22.body (rule22.integrals[0]!).2 (rule22.integrals[1]!).2 (S4.lp40ElementaryProofs_coeff1 rule22.result) (S4.lp40ElementaryProofs_coeff2 rule22.result) (by decide) (by decide)
  intro env guards t h
  have g0 := guards _ (show rule22.conditions[0]! ∈ rule22.conditions by simp [rule22])
  have g1 := guards _ (show rule22.conditions[1]! ∈ rule22.conditions by simp [rule22])
  norm_num [rule22, Cond.Holds, Defined, eval, Interp.real] at g0 g1
  have nz : env "b" ≠ 0 := by
    intro hz
    rw [hz] at g0 g1
    norm_num at g0 g1
    simp [g1] at g0
  norm_num [rule22, S4.lp40ElementaryProofs_coeff1, S4.lp40ElementaryProofs_coeff2, Toolkit.lp40ElementaryProofs_leftFactor, Defined, eval, Interp.real, nz] at h ⊢
  obtain ⟨⟨m, hm, bm⟩, n, hn, bn⟩ := h
  have hm' : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm]; simp)
  have plus : (m+1 < 0) → env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 := fun hh => bm (by omega)
  have lift : (env "a" + env "b" * Real.sin (env "e" + env "f"*t))^(m+1) =
      (env "a" + env "b" * Real.sin (env "e" + env "f"*t))^m * (env "a" + env "b" * Real.sin (env "e" + env "f"*t)) := by
    by_cases zero : env "a" + env "b" * Real.sin (env "e" + env "f"*t) = 0
    · have hpos : 0 ≤ m := by by_contra! hneg; exact bm hneg zero
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hpos
      rw [zero, mul_zero, zero_zpow _ (by omega)]
    · exact zpow_add_one₀ zero _
  simp only [hm,hn,hm',Option.some.injEq, exists_eq_left',lift]
  refine ⟨⟨bm,bn⟩,⟨plus,bn⟩,?_⟩
  field_simp [nz]
  ring

theorem rule22_complex : rule22.Holds .complex := by
  apply Toolkit.holds_of_two_constant_residuals rule22.body (rule22.integrals[0]!).2 (rule22.integrals[1]!).2 (S4.lp40ElementaryProofs_coeff1 rule22.result) (S4.lp40ElementaryProofs_coeff2 rule22.result) (by decide) (by decide)
  intro env guards t h
  have g0 := guards _ (show rule22.conditions[0]! ∈ rule22.conditions by simp [rule22])
  have g1 := guards _ (show rule22.conditions[1]! ∈ rule22.conditions by simp [rule22])
  norm_num [rule22, Cond.Holds, Defined, eval, Interp.complex] at g0 g1
  have nz : env "b" ≠ 0 := by
    intro hz
    rw [hz] at g0 g1
    norm_num at g0 g1
    simp [g1] at g0
  norm_num [rule22, S4.lp40ElementaryProofs_coeff1, S4.lp40ElementaryProofs_coeff2, Toolkit.lp40ElementaryProofs_leftFactor, Defined, eval, Interp.complex, nz] at h ⊢
  obtain ⟨⟨m, hm, bm⟩, n, hn, bn⟩ := h
  have hm' : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm]; simp)
  have plus : (m+1 < 0) → env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 := fun hh => bm (by omega)
  have lift : (env "a" + env "b" * Complex.sin (env "e" + env "f"*t))^(m+1) =
      (env "a" + env "b" * Complex.sin (env "e" + env "f"*t))^m * (env "a" + env "b" * Complex.sin (env "e" + env "f"*t)) := by
    by_cases zero : env "a" + env "b" * Complex.sin (env "e" + env "f"*t) = 0
    · have hpos : 0 ≤ m := by by_contra! hneg; exact bm hneg zero
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hpos
      rw [zero, mul_zero, zero_zpow _ (by omega)]
    · exact zpow_add_one₀ zero _
  simp only [hm,hn,hm',Option.some.injEq, exists_eq_left',lift]
  refine ⟨⟨bm,bn⟩,⟨plus,bn⟩,?_⟩
  field_simp [nz]
  ring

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR.IntegrationNum1
open OSR OSR.Calculus OSR.IntegrationFindings

def rule5_nondegenerate : CRule where
  id := "integration.rubi_4_1_3_1_r5_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))) (.int 0),
    .ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13113
  description := "RUBI 4.1.3.1 #5"
  provenance := _root_.OSR.Handoff.ReauthProposals.Helpers.migrated "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):5" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#5"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi4131r5Nondeg_complex : rule5_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule5_nondegenerate.conditions rule5_nondegenerate.body rule5_nondegenerate.result
  refine antideriv_open Calc.complex _ _ ?_
  intro env hcs t hF
  rcases hm : Interp.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule5_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.complex.toInt?_eq _ _).mp hm
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule5_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.complex.toInt?_eq _ _).mp hn
  have u0 : Interp.complex.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.complex.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.complex.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : Interp.complex.toInt? (-3 : ℂ) = some (-3) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.complex.toInt? (0 : ℂ) = some (0) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.complex.toInt? (1 : ℂ) = some (1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.complex.toInt? (2 : ℂ) = some (2) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.complex.toInt? (3 : ℂ) = some (3) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.complex.toInt? (4 : ℂ) = some (4) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))) (.int 0)) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have g4 := hcs (.ne (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int 0)) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g4
  have gb := hcs (.ne (.var "b") (.int 0)) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval] at gb
  have hdom := hF.self_of_nhds
  trigSimp [rule5_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domn : n < 0 → ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negm9 : m < 0 → ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negn9 : n < 0 → ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn9 : ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by
    by_cases h : n < 0
    · exact Or.inl (negn9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn9 posn9
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule5_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rule5_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rule5_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.complex.sin ((env "e" + (env "f" * t))))^2 + (Interp.complex.cos ((env "e" + (env "f" * t))))^2 = 1 := Complex.sin_sq_add_cos_sq _
    have weightedm8 := consecutive_deriv ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at weightedm8
    rw [← em] at weightedm8
    have scaledm8 := consecutive_mul ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at scaledm8
    have weightedn8 := consecutive_deriv ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at weightedn8
    rw [← en] at weightedn8
    have scaledn8 := consecutive_mul ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at scaledn8
    generalize ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at weightedm8 scaledm8 ⊢
    generalize ((env "a" + (env "b" * Interp.complex.sin ((env "e" + (env "f" * t))))))^m = M9 at weightedm8 scaledm8 ⊢
    generalize ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t))))))^(n - 1) = N8 at weightedn8 scaledn8 ⊢
    generalize ((env "c" + (env "d" * Interp.complex.sin ((env "e" + (env "f" * t))))))^n = N9 at weightedn8 scaledn8 ⊢
    field_simp
    generalize Interp.complex.sin (env "e"+env "f"*t) = S at trig weightedm8 weightedn8 ⊢
    generalize Interp.complex.cos (env "e"+env "f"*t) = C at trig ⊢
    have hfac1 : env "b"^2*C^2 = (env "a"-env "b"*S)*(env "a"+env "b"*S) := by
      linear_combination env "b"^2*trig - g1
    have hac : env "a"*env "c"+env "b"*env "d" = 0 := by
      apply (mul_left_cancel₀ gb)
      linear_combination env "a"*g0-env "d"*g1
    have hfac2 : env "b"*env "d"*C^2 = -(env "a"+env "b"*S)*(env "c"+env "d"*S) := by
      linear_combination env "b"*env "d"*trig + hac + S*g0
    have hmC : env "m"*M8*env "b"^2*C^2 = env "m"*M9*(env "a"-env "b"*S) := by
      linear_combination env "m"*M8*hfac1 - (env "a"-env "b"*S)*weightedm8
    have hnC : env "n"*N8*env "b"*env "d"*C^2 = -(env "n"*N9*(env "a"+env "b"*S)) := by
      linear_combination env "n"*N8*hfac2 + (env "a"+env "b"*S)*weightedn8
    apply (mul_left_cancel₀ gb)
    linear_combination M9*N9*g2 + env "B"*N9*hmC + env "B"*M9*hnC

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi4131r5Nondeg_real : rule5_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule5_nondegenerate.conditions rule5_nondegenerate.body rule5_nondegenerate.result
  refine antideriv_open Calc.real _ _ ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule5_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule5_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have u0 : Interp.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0 : ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1 : ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2 : ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3 : ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4 : ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have g2 := hcs (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))) (.int 0)) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have g3 := hcs (.ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g3
  have g4 := hcs (.ne (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int 0)) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g4
  have gb := hcs (.ne (.var "b") (.int 0)) (by simp [rule5_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval] at gb
  have hdom := hF.self_of_nhds
  trigSimp [rule5_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domn : n < 0 → ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negm9 : m < 0 → ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negn9 : n < 0 → ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn9 : ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) ≠ 0 ∨ 0 ≤ n := by
    by_cases h : n < 0
    · exact Or.inl (negn9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn9 posn9
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule5_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rule5_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rule5_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.real.sin ((env "e" + (env "f" * t))))^2 + (Interp.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have weightedm8 := consecutive_deriv ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at weightedm8
    rw [← em] at weightedm8
    have scaledm8 := consecutive_mul ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t)))))) (m - 1)
    simp only [show (m - 1) + 1 = m by omega] at scaledm8
    have weightedn8 := consecutive_deriv ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at weightedn8
    rw [← en] at weightedn8
    have scaledn8 := consecutive_mul ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t)))))) (n - 1)
    simp only [show (n - 1) + 1 = n by omega] at scaledn8
    generalize ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^(m - 1) = M8 at weightedm8 scaledm8 ⊢
    generalize ((env "a" + (env "b" * Interp.real.sin ((env "e" + (env "f" * t))))))^m = M9 at weightedm8 scaledm8 ⊢
    generalize ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t))))))^(n - 1) = N8 at weightedn8 scaledn8 ⊢
    generalize ((env "c" + (env "d" * Interp.real.sin ((env "e" + (env "f" * t))))))^n = N9 at weightedn8 scaledn8 ⊢
    field_simp
    generalize Interp.real.sin (env "e"+env "f"*t) = S at trig weightedm8 weightedn8 ⊢
    generalize Interp.real.cos (env "e"+env "f"*t) = C at trig ⊢
    have hfac1 : env "b"^2*C^2 = (env "a"-env "b"*S)*(env "a"+env "b"*S) := by
      linear_combination env "b"^2*trig - g1
    have hac : env "a"*env "c"+env "b"*env "d" = 0 := by
      apply (mul_left_cancel₀ gb)
      linear_combination env "a"*g0-env "d"*g1
    have hfac2 : env "b"*env "d"*C^2 = -(env "a"+env "b"*S)*(env "c"+env "d"*S) := by
      linear_combination env "b"*env "d"*trig + hac + S*g0
    have hmC : env "m"*M8*env "b"^2*C^2 = env "m"*M9*(env "a"-env "b"*S) := by
      linear_combination env "m"*M8*hfac1 - (env "a"-env "b"*S)*weightedm8
    have hnC : env "n"*N8*env "b"*env "d"*C^2 = -(env "n"*N9*(env "a"+env "b"*S)) := by
      linear_combination env "n"*N8*hfac2 + (env "a"+env "b"*S)*weightedn8
    apply (mul_left_cancel₀ gb)
    linear_combination M9*N9*g2 + env "B"*N9*hmC + env "B"*M9*hnC

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rule20_source_real : rule20_source.Holds .real := by
  apply Toolkit.pointwise rule20_source.body (rule20_source.integrals[0]!).2 (rule20_source.integrals[1]!).2 (Toolkit.firstCoeff rule20_source.result) (Toolkit.secondCoeff rule20_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule20_source.conditions[0]! ∈ rule20_source.conditions by simp [rule20_source])
  have g1 := guards _ (show rule20_source.conditions[1]! ∈ rule20_source.conditions by simp [rule20_source])
  have g2 := guards _ (show rule20_source.conditions[2]! ∈ rule20_source.conditions by simp [rule20_source])
  normalise [rule20_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_3_1_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_4_1_3_1_r9_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)]
  priority := 12649
  description := "RUBI 4.1.3.1 #9"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):9" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#9"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  change AntiderivHoldsUnder Interp.real "x" rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.result
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring1)
  have idx2 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring1)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx4 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx7 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx8 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx9 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx10 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx11 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx12 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by ring1)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rule9_nondegenerate.conditions[0]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rule9_nondegenerate.conditions[1]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rule9_nondegenerate.conditions[2]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have guard3 := hcs (rule9_nondegenerate.conditions[3]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard3
  have guard4 := hcs (rule9_nondegenerate.conditions[4]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard4
  have guard5 := hcs (rule9_nondegenerate.conditions[5]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rule9_nondegenerate, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  let S := Real.sin (env "e"+env "f"*t)
  let k := (env "B"*env "c"-env "A"*env "d") *
    (env "f"*((n:ℝ)+1)*((env "c")^2-(env "d")^2))⁻¹
  have hU : m<0 → env "a"+env "b"*Real.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have hV : n<0 → env "c"+env "d"*Real.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have ha : (env "a")^2-(env "b")^2=0 := by linear_combination guard1
  have hb : env "b" ≠ 0 := by
    intro hz
    have hza : env "a" = 0 := by simpa [hz] using ha
    simp [hz,hza] at guard0
  have coeff : (((n:ℝ)+1)*((env "c")^2-(env "d")^2))*(env "b")*(env "A"+env "B"*S) -
      (env "B"*env "c"-env "A"*env "d") *
        ((-S)*(env "b")*(env "c"+env "d"*S)+(m:ℝ)*(env "a"-env "b"*S)*(env "c"+env "d"*S)+
          env "b"*env "d"*((n:ℝ)+1)*(1-S^2)) = 0 := by
    linear_combination (env "c"+env "d"*S)*guard4 +
      S*(env "b")*(env "B"*env "c"-env "A"*env "d")*(env "c"+env "d"*S)*guard3
  refine ⟨?_,?_⟩
  · filter_upwards [hF] with w hw
    norm_num [rule9_nondegenerate, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at hw ⊢
    grind -ring
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule9_nondegenerate.result) =
        fun w => k * (Real.cos (env "e"+env "f"*w) * (env "a"+env "b"*Real.sin (env "e"+env "f"*w))^m *
          (env "c"+env "d"*Real.sin (env "e"+env "f"*w))^(n+1)) := by
      funext w
      norm_num [rule9_nondegenerate, eval, Interp.real, k, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
      simp only [sub_eq_add_neg]
      ring
    rw [hfun]
    apply ((Trig4142.primitive hU hV).const_mul k).congr_deriv
    norm_num [rule9_nondegenerate, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
    rw [Trig4142.cosineWeight m ha hb]
    simp only [show Real.sin (env "e"+env "f"*t) = S from rfl]
    generalize (env "a"+env "b"*S)^m = P
    generalize (env "c"+env "d"*S)^n = Q
    dsimp only [k]
    simp only [sub_eq_add_neg, mul_inv_rev] at *
    field_simp [*]
    linear_combination -P*Q*coeff

set_option maxHeartbeats 1000000 in
theorem rule9_nondegenerate_complex : rule9_nondegenerate.Holds .complex := by
  change AntiderivHoldsUnder Interp.complex "x" rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.result
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Interp.complex, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Interp.complex, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℂ) + 1) + -1) : ℂ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx1 : intValue? (((m:ℂ) + -1) : ℂ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring1)
  have idx2 : intValue? (((n:ℂ) + 1) : ℂ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring1)
  have idx3 : intValue? ((-1 + -1) : ℂ) = some (-2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx4 : intValue? ((2 + -1) : ℂ) = some (1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx5 : intValue? ((m:ℂ) : ℂ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx6 : intValue? ((n:ℂ) : ℂ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx7 : intValue? (-1 : ℂ) = some (-1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx8 : intValue? (-2 : ℂ) = some (-2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx9 : intValue? (0 : ℂ) = some (0) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx10 : intValue? (1 : ℂ) = some (1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx11 : intValue? (2 : ℂ) = some (2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx12 : intValue? (3 : ℂ) = some (3) :=
    (intValue?_eq _ _).mpr (by ring1)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rule9_nondegenerate.conditions[0]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rule9_nondegenerate.conditions[1]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rule9_nondegenerate.conditions[2]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have guard3 := hcs (rule9_nondegenerate.conditions[3]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard3
  have guard4 := hcs (rule9_nondegenerate.conditions[4]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard4
  have guard5 := hcs (rule9_nondegenerate.conditions[5]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rule9_nondegenerate, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  let S := Complex.sin (env "e"+env "f"*t)
  let k := (env "B"*env "c"-env "A"*env "d") *
    (env "f"*((n:ℂ)+1)*((env "c")^2-(env "d")^2))⁻¹
  have hU : m<0 → env "a"+env "b"*Complex.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have hV : n<0 → env "c"+env "d"*Complex.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have ha : (env "a")^2-(env "b")^2=0 := by linear_combination guard1
  have hb : env "b" ≠ 0 := by
    intro hz
    have hza : env "a" = 0 := by simpa [hz] using ha
    simp [hz,hza] at guard0
  have coeff : (((n:ℂ)+1)*((env "c")^2-(env "d")^2))*(env "b")*(env "A"+env "B"*S) -
      (env "B"*env "c"-env "A"*env "d") *
        ((-S)*(env "b")*(env "c"+env "d"*S)+(m:ℂ)*(env "a"-env "b"*S)*(env "c"+env "d"*S)+
          env "b"*env "d"*((n:ℂ)+1)*(1-S^2)) = 0 := by
    linear_combination (env "c"+env "d"*S)*guard4 +
      S*(env "b")*(env "B"*env "c"-env "A"*env "d")*(env "c"+env "d"*S)*guard3
  refine ⟨?_,?_⟩
  · filter_upwards [hF] with w hw
    norm_num [rule9_nondegenerate, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at hw ⊢
    grind -ring
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w) rule9_nondegenerate.result) =
        fun w => k * (Complex.cos (env "e"+env "f"*w) * (env "a"+env "b"*Complex.sin (env "e"+env "f"*w))^m *
          (env "c"+env "d"*Complex.sin (env "e"+env "f"*w))^(n+1)) := by
      funext w
      norm_num [rule9_nondegenerate, eval, Interp.complex, k, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
      simp only [sub_eq_add_neg]
      ring
    rw [hfun]
    apply ((TrigComplexPrimitive.primitive hU hV).const_mul k).congr_deriv
    norm_num [rule9_nondegenerate, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
    rw [TrigComplexPrimitive.cosineWeight m ha hb]
    simp only [show Complex.sin (env "e"+env "f"*t) = S from rfl]
    generalize (env "a"+env "b"*S)^m = P
    generalize (env "c"+env "d"*S)^n = Q
    dsimp only [k]
    simp only [sub_eq_add_neg, mul_inv_rev] at *
    field_simp [*]
    linear_combination -P*Q*coeff

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_3_1_r24 with non-degeneracy conditions (numerically checked) -/
def rule24_nondegenerate : CRule where
  id := "integration.rubi_4_1_3_1_r24_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B")))) (.var "d")))) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "c")) (.var "d")) (.app2 .mul (.var "B") (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "d") (.int 2))))))))) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app2 .add (.var "n") (.int 2)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "A")) (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)]
  priority := 13114
  description := "RUBI 4.1.3.1 #24"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):24" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#24"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule24_nondegenerate_real : rule24_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule24_nondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (rule24_nondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx1 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx2 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx9 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx14 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  have guard0 := hcs (rule24_nondegenerate.conditions[0]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard0
  have guard1 := hcs (rule24_nondegenerate.conditions[1]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard1
  have guard2 := hcs (rule24_nondegenerate.conditions[2]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard2
  have guard3 := hcs (rule24_nondegenerate.conditions[3]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard3
  have bound3 : 1 < m := by exact_mod_cast guard3
  have guard4 := hcs (rule24_nondegenerate.conditions[4]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard4
  have bound4 : n < -1 := by exact_mod_cast guard4
  have guard5 := hcs (rule24_nondegenerate.conditions[5]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rule24_nondegenerate, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule24_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by grind -ring
  have power0_1 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) (m + (-2)) 1 dom0)
  have power0_2 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) = W0
  have dom1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power1_1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^(n + (1)) = (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n * (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (TrigPower.shift (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) n 1 dom1)
  try simp only [power1_1]
  generalize (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n = W1
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_3_1_r6 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_4_1_3_1_r6_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12881
  description := "RUBI 4.1.3.1 #6"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):6" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#6"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  refine antiderivRec_lin2_def (I := Interp.real) rule6_nondegenerate.body (rule6_nondegenerate.integrals[0]!).2 (rule6_nondegenerate.integrals[1]!).2 (.app2 .mul (.var "B") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx1 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx2 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have guard0 := hcs (rule6_nondegenerate.conditions[0]!) (by simp [rule6_nondegenerate])
  norm_num [rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard0
  have guard1 := hcs (rule6_nondegenerate.conditions[1]!) (by simp [rule6_nondegenerate])
  norm_num [rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard1
  have guard2 := hcs (rule6_nondegenerate.conditions[2]!) (by simp [rule6_nondegenerate])
  norm_num [rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rule6_nondegenerate, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
    tauto
  · norm_num [Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
    tauto
  · filter_upwards [hF] with w hw
    norm_num [rule6_nondegenerate, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at hw ⊢
    grind -ring
  · filter_upwards [hF] with w hw
    norm_num [rule6_nondegenerate, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at hw ⊢
    tauto
  norm_num [rule6_nondegenerate, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
  have dom0 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power0_1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^(n + (1)) = (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n * (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    convert TrigPower.shift (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) n 1 dom0 using 2
  try simp only [power0_1]
  generalize (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n = W0
  field_simp [*]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_3_1_r18 with non-degeneracy conditions (numerically checked) -/
def rule18_nondegenerate : CRule where
  id := "integration.rubi_4_1_3_1_r18_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n"))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 0),
    .or (.int (.var "n")) (.eq (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0)),
    .ne (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int 0)]
  priority := 18331
  description := "RUBI 4.1.3.1 #18"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):18" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#18"

/-- integration.rubi_4_1_3_1_r19 with non-degeneracy conditions (numerically checked) -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_4_1_3_1_r19_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .or (.int (.var "n")) (.eq (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)]
  priority := 18320
  description := "RUBI 4.1.3.1 #19"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):19" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#19"

/-- integration.rubi_4_1_3_1_r21 with non-degeneracy conditions (numerically checked) -/
def rule21_nondegenerate : CRule where
  id := "integration.rubi_4_1_3_1_r21_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12650
  description := "RUBI 4.1.3.1 #21"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):21" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#21"

/-- integration.rubi_4_1_3_1_r23 with non-degeneracy conditions (numerically checked) -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_4_1_3_1_r23_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "B") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "d")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d"))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "B")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)]
  priority := 13733
  description := "RUBI 4.1.3.1 #23"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):23" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#23"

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule21_nondegenerate_real : rule21_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule21_nondegenerate.conditions rule21_nondegenerate.body
    rule21_nondegenerate.result rule21_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule21_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule21_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule21_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) ∧ env "c" + env "d" *
          Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rule21_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule21_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rule21_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rule21_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Real.sin (env "e" + env "f" * t)) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule21_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule21_nondegenerate.result) = fun w => env "B" * (env "d")⁻¹ * Φ "I1" w +
            -((env "B" * env "c" - env "A" * env "d") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule21_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.real (Function.update env "x" t) rule21_nondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "A" + env "B" * Real.sin (env "e" + env "f" * t)) *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rule21_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hC0⟩ := hD t hF.self_of_nhds
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = G0
    generalize hE : env "c" + env "d" * Real.sin (env "e" + env "f" * t) = Dz at hC0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rule21_nondegenerate_complex : rule21_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule21_nondegenerate.conditions rule21_nondegenerate.body
    rule21_nondegenerate.result rule21_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule21_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule21_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule21_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) ∧ env "c" + env "d" *
          Complex.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rule21_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule21_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rule21_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hd]
  · simp only [rule21_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule21_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule21_nondegenerate.result) = fun w => env "B" * (env "d")⁻¹ * Φ "I1" w +
            -((env "B" * env "c" - env "A" * env "d") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule21_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.complex (Function.update env "x" t) rule21_nondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "A" + env "B" * Complex.sin (env "e" + env "f" * t)) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rule21_nondegenerate, eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hC0⟩ := hD t hF.self_of_nhds
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = G0
    generalize hE : env "c" + env "d" * Complex.sin (env "e" + env "f" * t) = Dz at hC0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule23_nondegenerate_real : rule23_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
    rule23_nondegenerate.result rule23_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn1v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule23_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn4_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc4
  have hn4_1 : env "d" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc4
  have hn4_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc4
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  have hb3 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule23_nondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule23_nondegenerate.body →
      (m < 0 → (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule23_nondegenerate, Defined, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn1 hn2 hn4_0 hn4_1 hn4_2 ⊢
    tauto
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "c" +
        (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "d" * (env "n" + 1)) *
        ((env "B" * (((env "b" * env "c") + (((-1) * env "a") * env "d"))) ^ 2) +
        ((((-1) * env "A") * env "d") *
        ((((env "a") ^ 2 * env "c") + ((env "b") ^ 2 * env "c")) +
        ((((-2) * env "a") * env "b") * env "d"))))) +
        (((-1) *
        ((((env "B" * env "c") + (((-1) * env "A") * env "d")) *
        ((((env "a") ^ 2 * (env "d") ^ 2) * (env "n" + 2)) +
        ((env "b") ^ 2 * ((env "c") ^ 2 + ((env "d") ^ 2 * (env "n" + 1)))))) +
        ((((2 * env "a") * env "b") * env "d") *
        ((((env "A" * env "c") * env "d") * (env "n" + 2)) +
        (((-1) * env "B") * ((env "c") ^ 2 + ((env "d") ^ 2 * (env "n" + 1)))))))) *
        Real.sin ((env "e" + (env "f" * t))))) +
        (((((((-1) * (env "b") ^ 2) * env "B") * env "d") * (env "n" + 1)) *
        ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))) *
        (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule23_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule23_nondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "A") * env "d")) *
            (((env "b" * env "c") + (((-1) * env "a") * env "d"))) ^ 2) *
            Real.cos ((env "e" + (env "f" * w)))) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "f" * (env "d") ^ 2) * (env "n" + 1)) *
            ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) +
            ((-1) *
            ((((env "d") ^ 2 * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule23_nondegenerate, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule23_nondegenerate.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m)) *
        (env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) := by
      simp [rule23_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((((env "B" * env "c") + (((-1) * env "A") * env "d")) *
        (((env "b" * env "c") +
        (((-1) * env "a") *
        env "d"))) ^ 2))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((((env "f" * (env "d") ^ 2) * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn4_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "a"^2*env "d"^4 +
          2*env "A"*env "a"*env "b"*env "c"*env "d"^3 - env "A"*env "b"^2*env "c"^2*env "d"^2 +
          env "B"*env "a"^2*env "c"*env "d"^3 - 2*env "B"*env "a"*env "b"*env "c"^2*env "d"^2 +
          env "B"*env "b"^2*env "c"^3*env "d") * hP
    · have hdm : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "a"^2*env "c"*env "d"^4*env "f"*P*((m : ℤ) : ℝ) -
          env "A"*env "a"^2*env "c"*env "d"^4*env "f"*P -
          env "A"*env "a"^2*env "d"^5*env "f"*P*S*((m : ℤ) : ℝ) -
          env "A"*env "a"^2*env "d"^5*env "f"*P*S +
          2*env "A"*env "a"*env "b"*env "c"^2*env "d"^3*env "f"*P*((m : ℤ) : ℝ) +
          2*env "A"*env "a"*env "b"*env "c"^2*env "d"^3*env "f"*P +
          2*env "A"*env "a"*env "b"*env "c"*env "d"^4*env "f"*P*S*((m : ℤ) : ℝ) +
          2*env "A"*env "a"*env "b"*env "c"*env "d"^4*env "f"*P*S -
          env "A"*env "b"^2*env "c"^3*env "d"^2*env "f"*P*((m : ℤ) : ℝ) -
          env "A"*env "b"^2*env "c"^3*env "d"^2*env "f"*P -
          env "A"*env "b"^2*env "c"^2*env "d"^3*env "f"*P*S*((m : ℤ) : ℝ) -
          env "A"*env "b"^2*env "c"^2*env "d"^3*env "f"*P*S +
          env "B"*env "a"^2*env "c"^2*env "d"^3*env "f"*P*((m : ℤ) : ℝ) +
          env "B"*env "a"^2*env "c"^2*env "d"^3*env "f"*P +
          env "B"*env "a"^2*env "c"*env "d"^4*env "f"*P*S*((m : ℤ) : ℝ) +
          env "B"*env "a"^2*env "c"*env "d"^4*env "f"*P*S -
          2*env "B"*env "a"*env "b"*env "c"^3*env "d"^2*env "f"*P*((m : ℤ) : ℝ) -
          2*env "B"*env "a"*env "b"*env "c"^3*env "d"^2*env "f"*P -
          2*env "B"*env "a"*env "b"*env "c"^2*env "d"^3*env "f"*P*S*((m : ℤ) : ℝ) -
          2*env "B"*env "a"*env "b"*env "c"^2*env "d"^3*env "f"*P*S +
          env "B"*env "b"^2*env "c"^4*env "d"*env "f"*P*((m : ℤ) : ℝ) +
          env "B"*env "b"^2*env "c"^4*env "d"*env "f"*P +
          env "B"*env "b"^2*env "c"^3*env "d"^2*env "f"*P*S*((m : ℤ) : ℝ) +
          env "B"*env "b"^2*env "c"^3*env "d"^2*env "f"*P*S) * hP

theorem rule23_nondegenerate_complex : rule23_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
    rule23_nondegenerate.result rule23_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn1v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule23_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)) (by simp [rule23_nondegenerate])
  have hn4_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc4
  have hn4_1 : env "d" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc4
  have hn4_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc4
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb3 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule23_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule23_nondegenerate.body →
      (m < 0 → (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule23_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule23_nondegenerate, Defined, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn1 hn2 hn4_0 hn4_1 hn4_2 ⊢
    tauto
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "c" +
        (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "d" * (env "n" + 1)) *
        ((env "B" * (((env "b" * env "c") + (((-1) * env "a") * env "d"))) ^ 2) +
        ((((-1) * env "A") * env "d") *
        ((((env "a") ^ 2 * env "c") + ((env "b") ^ 2 * env "c")) +
        ((((-2) * env "a") * env "b") * env "d"))))) +
        (((-1) *
        ((((env "B" * env "c") + (((-1) * env "A") * env "d")) *
        ((((env "a") ^ 2 * (env "d") ^ 2) * (env "n" + 2)) +
        ((env "b") ^ 2 * ((env "c") ^ 2 + ((env "d") ^ 2 * (env "n" + 1)))))) +
        ((((2 * env "a") * env "b") * env "d") *
        ((((env "A" * env "c") * env "d") * (env "n" + 2)) +
        (((-1) * env "B") * ((env "c") ^ 2 + ((env "d") ^ 2 * (env "n" + 1)))))))) *
        Complex.sin ((env "e" + (env "f" * t))))) +
        (((((((-1) * (env "b") ^ 2) * env "B") * env "d") * (env "n" + 1)) *
        ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))) *
        (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule23_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule23_nondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "A") * env "d")) *
            (((env "b" * env "c") + (((-1) * env "a") * env "d"))) ^ 2) *
            Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "f" * (env "d") ^ 2) * (env "n" + 1)) *
            ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) +
            ((-1) *
            ((((env "d") ^ 2 * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule23_nondegenerate, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule23_nondegenerate.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m)) *
        (env "A" + (env "B" * Complex.sin ((env "e" + (env "f" * t))))) := by
      simp [rule23_nondegenerate, eval, Interp.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((((env "B" * env "c") + (((-1) * env "A") * env "d")) *
        (((env "b" * env "c") +
        (((-1) * env "a") *
        env "d"))) ^ 2))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((((env "f" * (env "d") ^ 2) * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn4_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "a"^2*env "d"^4 +
          2*env "A"*env "a"*env "b"*env "c"*env "d"^3 - env "A"*env "b"^2*env "c"^2*env "d"^2 +
          env "B"*env "a"^2*env "c"*env "d"^3 - 2*env "B"*env "a"*env "b"*env "c"^2*env "d"^2 +
          env "B"*env "b"^2*env "c"^3*env "d") * hP
    · have hdm : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
        by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "a"^2*env "c"*env "d"^4*env "f"*P*((m : ℤ) : ℂ) -
          env "A"*env "a"^2*env "c"*env "d"^4*env "f"*P -
          env "A"*env "a"^2*env "d"^5*env "f"*P*S*((m : ℤ) : ℂ) -
          env "A"*env "a"^2*env "d"^5*env "f"*P*S +
          2*env "A"*env "a"*env "b"*env "c"^2*env "d"^3*env "f"*P*((m : ℤ) : ℂ) +
          2*env "A"*env "a"*env "b"*env "c"^2*env "d"^3*env "f"*P +
          2*env "A"*env "a"*env "b"*env "c"*env "d"^4*env "f"*P*S*((m : ℤ) : ℂ) +
          2*env "A"*env "a"*env "b"*env "c"*env "d"^4*env "f"*P*S -
          env "A"*env "b"^2*env "c"^3*env "d"^2*env "f"*P*((m : ℤ) : ℂ) -
          env "A"*env "b"^2*env "c"^3*env "d"^2*env "f"*P -
          env "A"*env "b"^2*env "c"^2*env "d"^3*env "f"*P*S*((m : ℤ) : ℂ) -
          env "A"*env "b"^2*env "c"^2*env "d"^3*env "f"*P*S +
          env "B"*env "a"^2*env "c"^2*env "d"^3*env "f"*P*((m : ℤ) : ℂ) +
          env "B"*env "a"^2*env "c"^2*env "d"^3*env "f"*P +
          env "B"*env "a"^2*env "c"*env "d"^4*env "f"*P*S*((m : ℤ) : ℂ) +
          env "B"*env "a"^2*env "c"*env "d"^4*env "f"*P*S -
          2*env "B"*env "a"*env "b"*env "c"^3*env "d"^2*env "f"*P*((m : ℤ) : ℂ) -
          2*env "B"*env "a"*env "b"*env "c"^3*env "d"^2*env "f"*P -
          2*env "B"*env "a"*env "b"*env "c"^2*env "d"^3*env "f"*P*S*((m : ℤ) : ℂ) -
          2*env "B"*env "a"*env "b"*env "c"^2*env "d"^3*env "f"*P*S +
          env "B"*env "b"^2*env "c"^4*env "d"*env "f"*P*((m : ℤ) : ℂ) +
          env "B"*env "b"^2*env "c"^4*env "d"*env "f"*P +
          env "B"*env "b"^2*env "c"^3*env "d"^2*env "f"*P*S*((m : ℤ) : ℂ) +
          env "B"*env "b"^2*env "c"^3*env "d"^2*env "f"*P*S) * hP

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule19_nondegenerate.conditions rule19_nondegenerate.body
    rule19_nondegenerate.result rule19_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule19_nondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule19_nondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule19_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule19_nondegenerate])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule19_nondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)) (by simp [rule19_nondegenerate])
  have hn5_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc5
  have hn5_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc5
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hb3 : k < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule19_nondegenerate])
    have h' : ((k : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkk]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule19_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule19_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm, emk1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule19_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn2 hn5_0 hn5_1 hda hdb ⊢
    tauto
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1)) *
        (((env "A" * (((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "n" + 1)))) +
        (((-1) * env "B") *
        (((env "a" * env "c") * env "m") + ((env "b" * env "d") * (env "n" + 1))))) +
        (((env "b" * ((env "B" * env "c") + (((-1) * env "A") * env "d"))) *
        ((env "m" + env "n") + 2)) * Real.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, emk1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule19_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule19_nondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "A") * env "d")) *
            Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w)))))) ^ (k + 1)) *
            (((env "f" * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) +
            (1 * (((env "b" * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule19_nondegenerate, eval, recEnv, Interp.real, hkm, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule19_nondegenerate.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        (env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) := by
      simp [rule19_nondegenerate, eval, Interp.real, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((env "B" * env "c") +
        (((-1) * env "A") *
        env "d")))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "f" * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hn5_1c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) -
            env "A"*env "c"*env "d"^2*Pk - env "A"*env "d"^3*Pk*S*((k : ℤ) : ℝ) -
            env "A"*env "d"^3*Pk*S + env "B"*env "c"^2*env "d"*Pk*((k : ℤ) : ℝ) +
            env "B"*env "c"^2*env "d"*Pk + env "B"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℝ) +
            env "B"*env "c"*env "d"^2*Pk*S) * hP + (0) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
          by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) - env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm - env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) - env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "A"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) - 2*env "A"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) - env "A"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) - env "A"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) - env "A"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2 + env "B"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) + env "B"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm + env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) + env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S + env "B"*env "b"^2*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℝ) + env "B"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) + 2*env "B"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) + env "B"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*S + env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) + env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) + env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S^2) * hP + (env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) + 2*env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) + env "A"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) - env "B"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℝ) - 2*env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) - env "B"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ)) * hr1

set_option maxHeartbeats 1000000 in
theorem rule19_nondegenerate_complex : rule19_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule19_nondegenerate.conditions rule19_nondegenerate.body
    rule19_nondegenerate.result rule19_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule19_nondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule19_nondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule19_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule19_nondegenerate])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule19_nondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)) (by simp [rule19_nondegenerate])
  have hn5_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc5
  have hn5_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc5
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h
  have hb3 : k < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule19_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkk, Complex.ext_iff] at h
    have h' : ((k : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule19_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule19_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkm, emk1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule19_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn2 hn5_0 hn5_1 hda hdb ⊢
    tauto
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1)) *
        (((env "A" * (((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "n" + 1)))) +
        (((-1) * env "B") *
        (((env "a" * env "c") * env "m") + ((env "b" * env "d") * (env "n" + 1))))) +
        (((env "b" * ((env "B" * env "c") + (((-1) * env "A") * env "d"))) *
        ((env "m" + env "n") + 2)) * Complex.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, emk1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule19_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule19_nondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "A") * env "d")) *
            Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (k + 1)) *
            (((env "f" * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) +
            (1 * (((env "b" * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule19_nondegenerate, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule19_nondegenerate.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        (env "A" + (env "B" * Complex.sin ((env "e" + (env "f" * t))))) := by
      simp [rule19_nondegenerate, eval, Interp.complex, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((env "B" * env "c") +
        (((-1) * env "A") *
        env "d")))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "f" * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hn5_1c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "c"*env "d"^2*Pk*((k : ℤ) : ℂ) -
            env "A"*env "c"*env "d"^2*Pk - env "A"*env "d"^3*Pk*S*((k : ℤ) : ℂ) -
            env "A"*env "d"^3*Pk*S + env "B"*env "c"^2*env "d"*Pk*((k : ℤ) : ℂ) +
            env "B"*env "c"^2*env "d"*Pk + env "B"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℂ) +
            env "B"*env "c"*env "d"^2*Pk*S) * hP + (0) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
          1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℂ) - env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm - env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) - env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) - env "A"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) - 2*env "A"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) - env "A"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) - env "A"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) - env "A"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2 + env "B"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℂ) + env "B"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm + env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) + env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S + env "B"*env "b"^2*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℂ) + env "B"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) + 2*env "B"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) + env "B"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*S + env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) + env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) + env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S^2) * hP + (env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) + 2*env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) + env "A"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) - env "B"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℂ) - 2*env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) - env "B"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ)) * hr1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule18_nondegenerate_real : rule18_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule18_nondegenerate.conditions rule18_nondegenerate.body
    rule18_nondegenerate.result rule18_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule18_nondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule18_nondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule18_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule18_nondegenerate])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule18_nondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int 0)) (by simp [rule18_nondegenerate])
  have hn5_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc5
  have hn5_1 : (env "m" + env "n") + 1 ≠ 0 := by
    have h := hc5
    simp [Cond.Holds, Defined, eval] at h
    tauto
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule18_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule18_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hb3 : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule18_nondegenerate])
    have h' : (0 : ℝ) < ((k : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkk]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule18_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule18_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule18_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm, emmk1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule18_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, hkk,
        Toolkit.intValue_real_neg_one] at h hn0 hn2 hn5_0 hn5_1 hda hdb ⊢
    tauto
  · simp only [rule18_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1)) *
        (((((env "A" * env "b") * env "c") * ((env "m" + env "n") + 1)) +
        (env "B" * (((env "a" * env "c") * env "m") + ((env "b" * env "d") * env "n")))) +
        (((((env "A" * env "b") * env "d") * ((env "m" + env "n") + 1)) +
        (env "B" * (((env "a" * env "d") * env "m") + ((env "b" * env "c") * env "n")))) *
        Real.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, emmk1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule18_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule18_nondegenerate.result) =
            fun w => ((((((-1) * env "B") * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w)))))) ^ (k)) *
            ((env "f" * ((env "m" + env "n") + 1)))⁻¹) +
            (1 * ((env "b" * ((env "m" + env "n") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule18_nondegenerate, eval, recEnv, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule18_nondegenerate.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        (env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) := by
      simp [rule18_nondegenerate, eval, Interp.real, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "B"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "f" * ((env "m" + env "n") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn5_1c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "B"*env "d"*Pk*((k : ℤ) : ℝ)) * hP + (0) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
          by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "B"*env "a"*env "b"*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) -
            env "B"*env "b"^2*env "c"*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            env "B"*env "b"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ)) * hP +
            (env "B"*env "c"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "B"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ)) * hr1

set_option maxHeartbeats 1000000 in
theorem rule18_nondegenerate_complex : rule18_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule18_nondegenerate.conditions rule18_nondegenerate.body
    rule18_nondegenerate.result rule18_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule18_nondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule18_nondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule18_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule18_nondegenerate])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule18_nondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int 0)) (by simp [rule18_nondegenerate])
  have hn5_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc5
  have hn5_1 : (env "m" + env "n") + 1 ≠ 0 := by
    have h := hc5
    simp [Cond.Holds, Defined, eval] at h
    tauto
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule18_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule18_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h
  have hb3 : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule18_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkk, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((k : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule18_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule18_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule18_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkm, emmk1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule18_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm, hkk,
        Toolkit.intValue_complex_neg_one] at h hn0 hn2 hn5_0 hn5_1 hda hdb ⊢
    tauto
  · simp only [rule18_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1)) *
        (((((env "A" * env "b") * env "c") * ((env "m" + env "n") + 1)) +
        (env "B" * (((env "a" * env "c") * env "m") + ((env "b" * env "d") * env "n")))) +
        (((((env "A" * env "b") * env "d") * ((env "m" + env "n") + 1)) +
        (env "B" * (((env "a" * env "d") * env "m") + ((env "b" * env "c") * env "n")))) *
        Complex.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, emmk1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule18_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule18_nondegenerate.result) =
            fun w => ((((((-1) * env "B") * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (k)) *
            ((env "f" * ((env "m" + env "n") + 1)))⁻¹) +
            (1 * ((env "b" * ((env "m" + env "n") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule18_nondegenerate, eval, recEnv, Interp.complex, hkm, hkk, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule18_nondegenerate.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        (env "A" + (env "B" * Complex.sin ((env "e" + (env "f" * t))))) := by
      simp [rule18_nondegenerate, eval, Interp.complex, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "B"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "f" * ((env "m" + env "n") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn5_1c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((k : ℤ) : ℂ) + 1 ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
        rw [div_eq_iff hden]
        linear_combination (-env "B"*env "d"*Pk*((k : ℤ) : ℂ)) * hP + (0) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
          1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "B"*env "a"*env "b"*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℂ) -
            env "B"*env "b"^2*env "c"*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "B"*env "b"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            env "B"*env "b"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ)) * hP +
            (env "B"*env "c"*env "f"*Pk*Pm*((m : ℤ) : ℂ) +
            env "B"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ)) * hr1

end

section
open OSR OSR.IntegrationNum1

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  show Toolkit.rubi4131r5Nondeg.Holds .real
  exact rubi4131r5Nondeg_real

theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := by
  show Toolkit.rubi4131r5Nondeg.Holds .complex
  exact rubi4131r5Nondeg_complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.3.1 #2: `(a + b sin) (c + d sin) = a c cos²`. -/
theorem rubi4131r2_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨q1, q2, ⟨M, hM⟩, -⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨h1, h2⟩ := hF
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := by simpa using q2
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [hb]; ring)
  have hbd : b * d = -(a * c) := by
    apply mul_left_cancel₀ ha
    linear_combination b * q1 + c * q2
  have e1 : ∀ x, (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) = (a * c) * I.cos
    (e + f * x) ^ 2 := by
    intro x
    linear_combination I.sin (e + f * x) ^ 2 * hbd + I.sin (e + f * x) * q1 - a * c * fc.sq
      (e + f * x)
  have hc : c ≠ 0 := by
    intro h0
    have h := mul_ne_zero (K.ne_zero _ _ h1.self_of_nhds) (K.ne_zero _ _ h2.self_of_nhds)
    rw [e1 t, h0] at h
    simp at h
  have hv : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1, h2] with x h1 h2 h0
    have h := mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)
    rw [e1 x, h0] at h
    simp at h
  refine ⟨⟨hv.mono fun x h => K.int_defined _ _ h, h2.mono fun x h => K.defined_of_eq (-M) h
    (by push_cast; ring)⟩, fun Φ h => ⟨⟨K.int_defined _ _ ha, K.int_defined _ _ hc⟩, ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  have e2 := congrArg (· ^ M) (e1 t)
  simp only [mul_zpow] at e2
  rw [K.pow_eq (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.sin (e + f * t)) n * (A + B * I.sin (e + f * t)) * e2
    | linear_combination P.pow (c + d * I.sin (e + f * t)) n * (A + B * I.sin (e + f * t)) * e2
    | grind

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rubi4131r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rubi4131r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_3_1.rule21_listRule21
  _root_.OSR.Rubi.S4_1_3_1.rule37_listRule37
  _root_.OSR.Rubi.S4_1_3_1.rule9
  _root_.OSR.Rubi.S4_1_4_1.rule7
  _root_.OSR.Rubi.S4_1_4_2.rule13
  _root_.OSR.Rubi.S4_1_4_2.rule35
  _root_.OSR.Rubi.S4_1_4_2.rule4
  _root_.OSR.Rubi.S4_1_3_1.rule6_listRule6
  _root_.OSR.Rubi.S4_1_4_1.rule1
  _root_.OSR.Rubi.S4_1_4_1.rule10
  _root_.OSR.Rubi.S4_1_4_1.rule13
  _root_.OSR.Rubi.S4_1_4_1.rule6
  _root_.OSR.Rubi.S4_1_4_2.rule20
  _root_.OSR.Rubi.S4_1_4_2.rule3_listRule3
  _root_.OSR.Rubi.S4_1_3_1.rule24
  _root_.OSR.Rubi.S4_1_3_1.rule5
  _root_.OSR.Rubi.S4_1_4_1.rule11
  _root_.OSR.Rubi.S4_1_4_1.rule12
  _root_.OSR.Rubi.S4_1_4_1.rule2
  _root_.OSR.Rubi.S4_1_4_2.rule1
  _root_.OSR.Rubi.S4_1_4_2.rule14
  _root_.OSR.Rubi.S4_1_4_2.rule19
  _root_.OSR.Rubi.S4_1_4_2.rule2
  _root_.OSR.Rubi.S4_1_4_2.rule36
  _root_.OSR.Rubi.S4_1_3_1.rule34
  _root_.OSR.Rubi.S4_1_3_1.rule23_listRule23
  _root_.OSR.Rubi.S4_1_4_1.rule3
  _root_.OSR.Rubi.S4_1_4_1.rule15
  _root_.OSR.Rubi.S4_1_4_2.rule17
  _root_.OSR.Rubi.S4_1_4_2.rule18
  _root_.OSR.Rubi.S4_1_4_2.rule6
  _root_.OSR.Rubi.S4_1_4_1.rule14
  _root_.OSR.Rubi.S4_1_4_1.rule5
  _root_.OSR.Rubi.S4_1_4_2.rule11
  _root_.OSR.Rubi.S4_1_4_2.rule12
  _root_.OSR.Rubi.S4_1_4_2.rule5
  _root_.OSR.Rubi.S4_1_3_1.rule18
  _root_.OSR.Rubi.S4_1_3_1.rule19
  _root_.OSR.Rubi.S4_1_4_2.rule15
  _root_.OSR.Rubi.S4_1_4_2.rule16
  _root_.OSR.Rubi.S4_1_4_2.rule7_listRule7
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.3.1 #3: rewriting as another integral. -/
theorem r4131c3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body
      rule3.result rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  have hb1 := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hb10
  grind

theorem rule3_fractional_real : rule3.HoldsF .real :=
  r4131c3_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  r4131c3_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.3.1 #5: closed form. -/
theorem rubi4131r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" Toolkit.rubi4131r5Nondeg.conditions
      Toolkit.rubi4131r5Nondeg.body
      Toolkit.rubi4131r5Nondeg.result := by
  intro env hcs t hF
  simp [Toolkit.rubi4131r5Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, he3, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : m + n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real := by
  show Toolkit.rubi4131r5Nondeg.HoldsF .real
  exact rubi4131r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex := by
  show Toolkit.rubi4131r5Nondeg.HoldsF .complex
  exact rubi4131r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

omit [CharZero 𝕜] in
/-- 4.1.3.1 #6: splitting into two integrals. -/
theorem rubi4131r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body
      rule6_nondegenerate.result rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "A" = A, env "B" = B at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hd⟩ := hcs
  obtain ⟨hb1, hb2⟩ := hF
  refine ⟨⟨⟨hb1, hb2.mono fun x h => K.defined_add_one h⟩, hb1, hb2⟩, fun Φ h1 h2 =>
    ⟨Or.inl hd, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ (K.ne_zero _ _ hb2.self_of_nhds)]
  field_simp
  ring

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi4131r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi4131r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 4.1.3.1 #9: closed form. -/
theorem rubi4131r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body
      rule9_nondegenerate.result := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, he2, he3, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
    grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  rubi4131r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  rubi4131r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.3.1 #18: lowering `n` by 1. -/
theorem rubi4131r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule18_nondegenerate.conditions
      rule18_nondegenerate.body
      rule18_nondegenerate.result rule18_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule18_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, -, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + n + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF .real :=
  rubi4131r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule18_nondegenerate_fractional_complex : rule18_nondegenerate.HoldsF .complex :=
  rubi4131r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.3.1 #19: raising `n` by 1. -/
theorem rubi4131r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule19_nondegenerate.conditions
      rule19_nondegenerate.body
      rule19_nondegenerate.result rule19_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule19_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rule19_nondegenerate_fractional_real : rule19_nondegenerate.HoldsF .real :=
  rubi4131r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule19_nondegenerate_fractional_complex : rule19_nondegenerate.HoldsF .complex :=
  rubi4131r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.3.1 #21: splitting into two integrals. -/
theorem rubi4131r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule21_nondegenerate.conditions
      rule21_nondegenerate.body
      rule21_nondegenerate.result rule21_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule21_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + 2⁻¹ = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind

theorem rule21_nondegenerate_fractional_real : rule21_nondegenerate.HoldsF .real :=
  rubi4131r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule21_nondegenerate_fractional_complex : rule21_nondegenerate.HoldsF .complex :=
  rubi4131r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.3.1 #22: splitting into two integrals. -/
theorem r4131c22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body
      rule22.result rule22.integrals := by
  intro env hcs t hF
  simp [rule22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : A * b + a * B = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hg1 hb10 hb20
    grind

theorem rule22_fractional_real : rule22.HoldsF .real :=
  r4131c22_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  r4131c22_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.3.1 #23: raising `n` by 1. -/
theorem rubi4131r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions
      rule23_nondegenerate.body
      rule23_nondegenerate.result rule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule23_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, hn3, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (c + d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : c + d * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hg1 hb10
  grind

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
  rubi4131r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
  rubi4131r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.3.1 #24: lowering `m` by 2 and raising `n` by 1. -/
theorem rubi4131r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions
      rule24_nondegenerate.body
      rule24_nondegenerate.result rule24_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule24_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1m.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
  grind

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real :=
  rubi4131r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF .complex :=
  rubi4131r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨hq1, hq2, -, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp3.1, H11⟩, ⟨⟨⟨H10, H11⟩, mul_ne_zero (mul_ne_zero (H2) (H4)) (H1)⟩, mul_ne_zero
      (mul_ne_zero (H2) (H3)) (H1)⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * b * (-(A * b) + B * a) * (a * m - a * n - b * m * I.sin
      (e + f * x) - b * n * I.sin (e + f * x)))) / (a * (2 * m + 1) * (a - b * I.sin (e + f * x)) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (-(A * b) + B * a) * (a * m - a * n - b * m * I.sin
      (e + f * x) - b * n * I.sin (e + f * x))) / (a * b * (2 * m + 1) * (a - b * I.sin
      (e + f * x)) * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : 2 * m + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_reduction Laws.real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_reduction Laws.complex

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨hq1, hq2, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H10, H11⟩, ⟨⟨⟨H10, H11⟩, mul_ne_zero (H4) (H1)⟩, mul_ne_zero (H7) (H1)⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * B * b * (a * m - a * n - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x)))) / ((m + n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * B * (a * m - a * n - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x))) / (b * (m + n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : m + n + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_reduction Laws.real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_reduction Laws.complex

theorem rule8_listRule8_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8_listRule8.conditions rule8_listRule8.body
        rule8_listRule8.result rule8_listRule8.integrals := by
  refine L.reduction (derivative% rule8_listRule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8_listRule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨hq1, hq2, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H10, H11⟩, ⟨⟨⟨H10, H11⟩, mul_ne_zero (H4) (H1)⟩, mul_ne_zero (H7) (H1)⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * B * b * (a * m - a * n - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x)))) / ((m + n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * B * (a * m - a * n - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x))) / (b * (m + n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : m + n + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule8_listRule8_fractional_real : rule8_listRule8.HoldsF .real :=
    rule8_listRule8_reduction Laws.real

theorem rule8_listRule8_fractional_complex : rule8_listRule8.HoldsF .complex :=
    rule8_listRule8_reduction Laws.complex

theorem rule10_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.reduction (derivative% rule10) rfl (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, H2, Ho1, Ho2, ⟨k1, hi1⟩, -, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hv1 : a * d + b * c ≠ 0 := fun h => mul_ne_zero (pow_ne_zero 2 H4) H2 (by
      linear_combination (b * c - a * d) * h + d ^ 2 * hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : d * f * (n + 1) * (b * c + a * d) ≠ 0 := by
    rw [show d * f * (n + 1) * (b * c + a * d) = (n + 1) * d * f * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H7)) (H5)) (hv1)
  have hn3 : d * (n + 1) * (b * c + a * d) ≠ 0 := by
    rw [show d * (n + 1) * (b * c + a * d) = (n + 1) * d * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H7)) (hv1)
  refine ⟨⟨hp1.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * b ^ 2 * (-(A * d) + B * c) * (2 * a * d * n + 2 * a * d + b * c *
      (k1 : 𝕜) - 2 * b * c + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x) *
      (k1 : 𝕜)))) / (2 * d * (n + 1) * (a + b * I.sin (e + f * x)) ^ 2 * (a * d + b * c)))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * (2 * A * a * d ^ 2 * n + 2 * A * a * d ^ 2 + A * b * c * d *
      (k1 : 𝕜) - 2 * A * b * c * d + 2 * A * b * d ^ 2 * n * I.sin
      (e + f * x) + A * b * d ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) + 2 * B * a * d ^ 2 * n * I.sin
      (e + f * x) + 2 * B * a * d ^ 2 * I.sin (e + f * x) - B * b * c ^ 2 *
      (k1 : 𝕜) + 2 * B * b * c ^ 2 - B * b * c * d * I.sin (e + f * x) *
      (k1 : 𝕜) + 2 * B * b * c * d * I.sin (e + f * x) + 2 * B * b * d ^ 2 * n * I.sin
      (e + f * x) ^ 2 + 2 * B * b * d ^ 2 * I.sin (e + f * x) ^ 2))) / (2 * d * (n + 1) *
      (a + b * I.sin (e + f * x)) ^ 2 * (a * d + b * c))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : b * c + a * d ≠ 0 := fun h => hv1 (by linear_combination h)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : b * c + a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_reduction Laws.real .real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_reduction Laws.complex .complex

theorem rule12_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.reduction (derivative% rule12) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, H2, Ho1, Hg1, ⟨k1, hi1⟩, -, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show a * f * (2 * ((k1 : 𝕜) / 2) + 1) = a * f * ((k1 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (H3) (H5)) (hn1)
  have hn3 : a * b * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show a * b * (2 * ((k1 : 𝕜) / 2) + 1) = a * b * ((k1 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn1)
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨⟨⟨H9, H10⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * (-(A * b) + B * a) * (2 * a * d * n + b * c *
      (k1 : 𝕜) + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x) * (k1 : 𝕜)))) /
      (2 * a * ((k1 : 𝕜) + 1) * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * ((-1) * 2 * A * a * d * n - A * b * c * (k1 : 𝕜) - 2 * A * b * d * n * I.sin
      (e + f * x) - A * b * d * I.sin (e + f * x) * (k1 : 𝕜) + B * a * c *
      (k1 : 𝕜) - 2 * B * a * d * n * I.sin (e + f * x) + B * a * d * I.sin (e + f * x) *
      (k1 : 𝕜) - 2 * B * b * d * n * I.sin (e + f * x) ^ 2)) / (2 * a * b * ((k1 : 𝕜) + 1) *
      (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (k1 : 𝕜) + 1 = 2 * ((k1 : 𝕜) / 2) + 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : 2 * ((k1 : 𝕜) / 2) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule12_fractional_real : rule12.HoldsF .real := rule12_reduction Laws.real .real

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_reduction Laws.complex .complex

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.reduction (derivative% rule13) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, H2, Ho1, -, ⟨k1, hi1⟩, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : a * f * (2 * ((k1 : 𝕜) / 2) + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show a * f * (2 * ((k1 : 𝕜) / 2) + 1) * (b * c + -1 * a * d) = (-1) *
        ((k1 : 𝕜) + 1) * a * f * (a * d - b * c) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (H5)) (hn2)
  have hn4 : a * (2 * ((k1 : 𝕜) / 2) + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show a * (2 * ((k1 : 𝕜) / 2) + 1) * (b * c + -1 * a * d) = (-1) * ((k1 : 𝕜) + 1) * a *
        (a * d - b * c) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨hp4.1, H11⟩, ⟨⟨⟨H10, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * b * (-(A * b) + B * a) * (2 * a * d * n + 2 * a * d + b * c *
      (k1 : 𝕜) + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x) *
      (k1 : 𝕜) + 2 * b * d * I.sin (e + f * x))) / (2 * a * ((k1 : 𝕜) + 1) * (a + b * I.sin
      (e + f * x)) * (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * ((-1) * 2 * A * a * d * n - 2 * A * a * d - A * b * c *
      (k1 : 𝕜) - 2 * A * b * d * n * I.sin (e + f * x) - A * b * d * I.sin (e + f * x) *
      (k1 : 𝕜) - 2 * A * b * d * I.sin (e + f * x) + B * a * c *
      (k1 : 𝕜) - 2 * B * a * d * n * I.sin (e + f * x) + B * a * d * I.sin (e + f * x) *
      (k1 : 𝕜) - 2 * B * a * d * I.sin (e + f * x) - 2 * B * b * d * n * I.sin
      (e + f * x) ^ 2 - 2 * B * b * d * I.sin (e + f * x) ^ 2))) / (2 * a * ((k1 : 𝕜) + 1) *
      (a + b * I.sin (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (k1 : 𝕜) + 1 = 2 * ((k1 : 𝕜) / 2) + 1 by ring]
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule13_fractional_real : rule13.HoldsF .real := rule13_reduction Laws.real .real

theorem rule13_fractional_complex : rule13.HoldsF .complex := rule13_reduction Laws.complex .complex

/-- `rule25` where the denominators of the result are not zero. -/
def rule25_nondegenerate : CRule := {rule25 with
  id := rule25.id ++ "_nondegenerate"
  conditions := rule25.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))
      (.int 0)]}

theorem rule25_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25_nondegenerate.conditions rule25_nondegenerate.body
        rule25_nondegenerate.result rule25_nondegenerate.integrals := by
  refine L.reduction (derivative% rule25_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule25_nondegenerate, rule25, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, H2, H3, Ho1, -, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 2) (r := P.pow (a + b * I.sin
      (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H9)⟩, mul_ne_zero
      (H6) (H9)⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * B * b * (a * d * n + a * d + b * c * m - b * c + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x)))) / (d * (m + n + 1) * (a + b * I.sin
      (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule25_nondegenerate_fractional_real : rule25_nondegenerate.HoldsF .real :=
    rule25_nondegenerate_reduction Laws.real

theorem rule25_nondegenerate_fractional_complex : rule25_nondegenerate.HoldsF .complex :=
    rule25_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rule15.body)
      rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, H2, Ho1, H3, H4, H5, H6, H7⟩ := hc
  have hv1 : a * d + b * c ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 H4))
      (by linear_combination (-1) * ((a * d - b * c) * h + (-d ^ 2) * hq1))
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : d * f * (n + 1) * (b * c + a * d) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show d * f * (n + 1) * (b * c + a * d) * I.root (a + b * I.sin (e + f * x)) 2 =
        (n + 1) * d * f * I.root (a + b * I.sin (e + f * x)) 2 * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H6)) (H5)) ((L.root_ne H9 H8)))
        (hv1)
  have hn3 : 2 * d * (n + 1) * (b * c + a * d) ≠ 0 := by
    rw [show 2 * d * (n + 1) * (b * c + a * d) = 2 * (n + 1) * d * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H6)) (hv1)
  refine ⟨⟨H9, hp1.1⟩, ⟨⟨⟨hp1.1, H9, hn2⟩, hn3⟩, fun _ => H8⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (c + d * I.sin (e + f * x)) n * b ^ 2 * (-(A * d) + B * c) *
      (2 * a * d * n + 2 * a * d - b * c + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin
      (e + f * x)))) / (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * (n + 1) * (a + b * I.sin
      (e + f * x)) * (a * d + b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_relation ((P.pow (c + d * I.sin (e + f * x)) n * (-(A * d) + B * c) *
      (2 * a * d * n + 2 * a * d - b * c - 2 * b * d * n * I.sin (e + f * x) - 3 * b * d * I.sin
      (e + f * x))) / (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * (n + 1) *
      (a * d + b * c))) hs1 ?_
  refine eq_of_relation ((P.pow (c + d * I.sin (e + f * x)) n * (-(A * d) + B * c) *
      (2 * a * d * n + 2 * a * d - b * c + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin
      (e + f * x))) / (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * (n + 1) * (a + b * I.sin
      (e + f * x)) * (a * d + b * c))) hq1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H9 H8)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : b * c + a * d ≠ 0 := fun h => hv1 (by linear_combination h)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : b * c + a * d = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by
      simp [Supported, rule15.heads], fun E _ => ⟨excludedIsolatedF_sine_sum (FunCalc.realWith E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 6) rfl))⟩,
    ((rule15_reduction (Laws.realWith E) (.realWith E)).away_one _)⟩⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by
      simp [Supported, rule15.heads], fun E _ => ⟨excludedIsolatedF_sine_sum
        (FunCalc.complexWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 6) rfl))⟩,
    ((rule15_reduction (Laws.complexWith E) (.complexWith E)).away_one _)⟩⟩

end

end OSR.Rubi.S4_1_3_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_3_1.rule19_complex : OSR.Rubi.S4_1_3_1.rule19.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_3_1.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_3_1.rule19, OSR.Rubi.S4_1_3_1.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h3 := h (.or (.int (.var "n")) (.eq (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0))) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_3_1.rule19_nondegenerate_complex

theorem OSR.Rubi.S4_1_3_1.rule19_fractional_complex : OSR.Rubi.S4_1_3_1.rule19.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_3_1.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_3_1.rule19, OSR.Rubi.S4_1_3_1.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h3 := h (.or (.int (.var "n")) (.eq (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0))) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_3_1.rule19_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_3_1.rule19_fractional_real : OSR.Rubi.S4_1_3_1.rule19.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_3_1.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_3_1.rule19, OSR.Rubi.S4_1_3_1.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h3 := h (.or (.int (.var "n")) (.eq (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0))) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_3_1.rule19_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_3_1.rule19_real : OSR.Rubi.S4_1_3_1.rule19.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_3_1.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_3_1.rule19, OSR.Rubi.S4_1_3_1.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h3 := h (.or (.int (.var "n")) (.eq (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0))) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule19])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_3_1.rule19_nondegenerate_real

theorem OSR.Rubi.S4_1_3_1.rule21_listRule21_complex : OSR.Rubi.S4_1_3_1.rule21_listRule21.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_3_1.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_3_1.rule21_listRule21, OSR.Rubi.S4_1_3_1.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_3_1.rule21_nondegenerate_complex

theorem OSR.Rubi.S4_1_3_1.rule21_listRule21_fractional_complex : OSR.Rubi.S4_1_3_1.rule21_listRule21.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_3_1.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_3_1.rule21_listRule21, OSR.Rubi.S4_1_3_1.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_3_1.rule21_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_3_1.rule21_listRule21_fractional_real : OSR.Rubi.S4_1_3_1.rule21_listRule21.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_3_1.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_3_1.rule21_listRule21, OSR.Rubi.S4_1_3_1.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_3_1.rule21_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_3_1.rule21_listRule21_real : OSR.Rubi.S4_1_3_1.rule21_listRule21.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_3_1.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_3_1.rule21_listRule21, OSR.Rubi.S4_1_3_1.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_3_1.rule21_nondegenerate_real

theorem OSR.Rubi.S4_1_3_1.rule23_listRule23_complex : OSR.Rubi.S4_1_3_1.rule23_listRule23.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_3_1.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23, OSR.Rubi.S4_1_3_1.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_3_1.rule23_nondegenerate_complex

theorem OSR.Rubi.S4_1_3_1.rule23_listRule23_fractional_complex : OSR.Rubi.S4_1_3_1.rule23_listRule23.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_3_1.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23, OSR.Rubi.S4_1_3_1.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_3_1.rule23_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_3_1.rule23_listRule23_fractional_real : OSR.Rubi.S4_1_3_1.rule23_listRule23.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_3_1.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23, OSR.Rubi.S4_1_3_1.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_3_1.rule23_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_3_1.rule23_listRule23_real : OSR.Rubi.S4_1_3_1.rule23_listRule23.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_3_1.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23, OSR.Rubi.S4_1_3_1.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule23_listRule23])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_3_1.rule23_nondegenerate_real

theorem OSR.Rubi.S4_1_3_1.rule24_fractional_complex : OSR.Rubi.S4_1_3_1.rule24.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_3_1.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_3_1.rule24, OSR.Rubi.S4_1_3_1.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_3_1.rule24_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_3_1.rule24_fractional_real : OSR.Rubi.S4_1_3_1.rule24.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_3_1.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_3_1.rule24, OSR.Rubi.S4_1_3_1.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_3_1.rule24_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_3_1.rule24_real : OSR.Rubi.S4_1_3_1.rule24.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_3_1.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_3_1.rule24, OSR.Rubi.S4_1_3_1.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_3_1.rule24])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_3_1.rule24_nondegenerate_real

theorem OSR.Rubi.S4_1_3_1.rule6_listRule6_fractional_complex : OSR.Rubi.S4_1_3_1.rule6_listRule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_3_1.rule6_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_3_1.rule6_listRule6, OSR.Rubi.S4_1_3_1.rule6_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_3_1.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_3_1.rule6_listRule6_fractional_real : OSR.Rubi.S4_1_3_1.rule6_listRule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_3_1.rule6_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_3_1.rule6_listRule6, OSR.Rubi.S4_1_3_1.rule6_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_3_1.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_3_1.rule6_listRule6_real : OSR.Rubi.S4_1_3_1.rule6_listRule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_3_1.rule6_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_3_1.rule6_listRule6, OSR.Rubi.S4_1_3_1.rule6_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_3_1.rule6_nondegenerate_real
