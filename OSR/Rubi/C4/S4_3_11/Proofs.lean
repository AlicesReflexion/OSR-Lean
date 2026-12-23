module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_3_10.Stated
public import OSR.Rubi.C4.S4_3_11.Stated
public import OSR.Rubi.C4.S4_3_1_1.Stated
public import OSR.Rubi.C4.S4_3_1_2.Stated
public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Rubi.C4.S4_3_2_3.Stated
public import OSR.Rubi.C4.S4_3_3_1.Stated
public import OSR.Rubi.C4.S4_3_4_1.Stated
public import OSR.Rubi.C4.S4_3_4_2.Stated
public import OSR.Rubi.C4.S4_3_9.Proofs1
public import OSR.Rubi.C4.S4_3_9.Stated
public import OSR.Rubi.C4.S4_5_11.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_11

section
attribute [local simp] _root_.OSR.Toolkit.sin3_2 _root_.OSR.Toolkit.sin3_1 _root_.OSR.Toolkit.sin2_1 _root_.OSR.Toolkit.sin1_2 _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.logThree _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.cos3_2 _root_.OSR.Toolkit.cos3_1 _root_.OSR.Toolkit.cos2_1 _root_.OSR.Toolkit.cos1_2 _root_.OSR.Toolkit.cos1_1 _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.S4_3_9.nearNonzero; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem r4311c1_n_binder (env : String → ℝ) (gs : ∀ g ∈ rule1.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rule1.conditions[0]! ∈ rule1.conditions by simp [rule1])
  have gp := gs _ (show rule1.conditions[1]! ∈ rule1.conditions by simp [rule1])
  norm_num [rule1, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

theorem rule1_real : rule1.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rule1.conditions[0]! ∈ rule1.conditions by simp [rule1])
  have gp := guards _ (show rule1.conditions[1]! ∈ rule1.conditions by simp [rule1])
  norm_num [rule1, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rule1, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env rule1.substs "x" "I1" z = z := by
    norm_num [rule1,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [rule1,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env rule1.substs "x" "I1" t), Defined .real (Function.update env "x" u) rule1.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rule1, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rule1.integrals[0]! ∈ rule1.integrals by simp [rule1])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env rule1.substs "x" "I1" t)) rule1.integrals[0]!.2) (substAt .real env rule1.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rule1, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] rule1.substs Φ "x" v) rule1.result) (eval .real (Function.update env "x" t) rule1.body) t
      simpa [rule1, substEnv,substAt,eval,Interp.real,unit] using d

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem r4311c2_n_binder (env : String → ℝ) (gs : ∀ g ∈ rule2.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rule2.conditions[0]! ∈ rule2.conditions by simp [rule2])
  have gp := gs _ (show rule2.conditions[1]! ∈ rule2.conditions by simp [rule2])
  norm_num [rule2, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

theorem rule2_real : rule2.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rule2.conditions[0]! ∈ rule2.conditions by simp [rule2])
  have gp := guards _ (show rule2.conditions[1]! ∈ rule2.conditions by simp [rule2])
  norm_num [rule2, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rule2, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env rule2.substs "x" "I1" z = z := by
    norm_num [rule2,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [rule2,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env rule2.substs "x" "I1" t), Defined .real (Function.update env "x" u) rule2.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rule2, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rule2.integrals[0]! ∈ rule2.integrals by simp [rule2])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env rule2.substs "x" "I1" t)) rule2.integrals[0]!.2) (substAt .real env rule2.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rule2, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] rule2.substs Φ "x" v) rule2.result) (eval .real (Function.update env "x" t) rule2.body) t
      simpa [rule2, substEnv,substAt,eval,Interp.real,unit] using d

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem r4511c1_n_binder (env : String → ℝ) (gs : ∀ g ∈ S4_5_11.rule1.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show S4_5_11.rule1.conditions[0]! ∈ S4_5_11.rule1.conditions by simp [S4_5_11.rule1])
  have gp := gs _ (show S4_5_11.rule1.conditions[1]! ∈ S4_5_11.rule1.conditions by simp [S4_5_11.rule1])
  norm_num [S4_5_11.rule1, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem r4511c2_n_binder (env : String → ℝ) (gs : ∀ g ∈ S4_5_11.rule2.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show S4_5_11.rule2.conditions[0]! ∈ S4_5_11.rule2.conditions by simp [S4_5_11.rule2])
  have gp := gs _ (show S4_5_11.rule2.conditions[1]! ∈ S4_5_11.rule2.conditions by simp [S4_5_11.rule2])
  norm_num [S4_5_11.rule2, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_3_11_r19 with non-degeneracy conditions (numerically checked) -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_4_3_11_r19_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "p", "m", "n", "q"]
  conditions := [.int (.var "n"),
    .ge (.var "m") (.var "n"),
    .eq (.var "q") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)]
  priority := 18025
  description := "RUBI 4.3.11 #19"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:19" "4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p.m#19"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule23_nondegenerate_real : rule23_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule23_nondegenerate.body (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (rule23_nondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Interp.real, Defined, eval, hq] at h
  have eq := (intValue?_eq _ _).mp hq
  have idx0 : intValue? (((((m:ℝ) + (-1*(n:ℝ))) + 1) + -1) : ℝ) = some (m - n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((((m:ℝ) + (-1*(n:ℝ))) + 1) : ℝ) = some (m - n + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*(n:ℝ))) : ℝ) = some (m - n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (((p:ℝ) + -1) : ℝ) = some (p - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard1 := hcs (rule23_nondegenerate.conditions[1]!) (by simp [rule23_nondegenerate])
  norm_num [rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : n ≤ m := by nextBound guard1
  have guard2 := hcs (rule23_nondegenerate.conditions[2]!) (by simp [rule23_nondegenerate])
  norm_num [rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rule23_nondegenerate.conditions[3]!) (by simp [rule23_nondegenerate])
  norm_num [rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have intGuard2 : (q : ℤ) = 1 := by exact_mod_cast guard2
  have h0 := hF.self_of_nhds
  norm_num [rule23_nondegenerate, Defined, eval, Interp.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule23_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have nonzeroN : n ≠ 0 := by grind
  have domN : n < 0 → t ≠ 0 := by grind -ring
  have leMN : n ≤ m := by omega
  have liftMN : t^(m + -n + 1) = t^(m + -n)*t := by
    simpa only [pow_one, Nat.cast_one] using TrigPower.shift t (m + -n) 1 (Or.inr (by omega))
  have joinMN : t^m = t^(m + -n) * t^(n + -1) * t := by
    by_cases ht : t=0
    · have hnn : ¬n<0 := fun hh => domN hh ht
      have hnpos : 0 < n := by omega
      have hmpos : m ≠ 0 := by omega
      simp [ht,zero_zpow _ hmpos]
    · rw [← zpow_add₀ ht, ← zpow_add_one₀ ht]; congr 1; omega
  generalize (env "a" + (env "b" * (t^n))) = Z at *
  simp only [intGuard2, zpow_one]
  have dom1 : (Fn.sec Z) ≠ 0 ∨ 0 ≤ (p + (-1)) := by nextDom
  have power1_1 : (Fn.sec Z)^p = (Fn.sec Z)^(p + (-1)) * (Fn.sec Z)^1 := by
    exact (congrArg (fun exponent : ℤ => (Fn.sec Z)^exponent)
      (show p = (p + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (Fn.sec Z) (p + (-1)) 1 dom1)
  try simp only [power1_1]
  generalize (Fn.sec Z)^(p + (-1)) = W1
  simp only [liftMN,joinMN]
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq Z
  generalize Real.sin Z = S at *
  generalize Real.cos Z = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_3_11_r20 with non-degeneracy conditions (numerically checked) -/
def rule24_nondegenerate : CRule where
  id := "integration.rubi_4_3_11_r20_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "p", "m", "n", "q"]
  conditions := [.int (.var "n"),
    .ge (.var "m") (.var "n"),
    .eq (.var "q") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)]
  priority := 18046
  description := "RUBI 4.3.11 #20"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:20" "4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p.m#20"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule24_nondegenerate_real : rule24_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule24_nondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (rule24_nondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Interp.real, Defined, eval, hq] at h
  have eq := (intValue?_eq _ _).mp hq
  have idx0 : intValue? (((((m:ℝ) + (-1*(n:ℝ))) + 1) + -1) : ℝ) = some (m - n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((((m:ℝ) + (-1*(n:ℝ))) + 1) : ℝ) = some (m - n + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*(n:ℝ))) : ℝ) = some (m - n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (((p:ℝ) + -1) : ℝ) = some (p - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard1 := hcs (rule24_nondegenerate.conditions[1]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : n ≤ m := by nextBound guard1
  have guard2 := hcs (rule24_nondegenerate.conditions[2]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rule24_nondegenerate.conditions[3]!) (by simp [rule24_nondegenerate])
  norm_num [rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have intGuard2 : (q : ℤ) = 1 := by exact_mod_cast guard2
  have h0 := hF.self_of_nhds
  norm_num [rule24_nondegenerate, Defined, eval, Interp.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule24_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have nonzeroN : n ≠ 0 := by grind
  have domN : n < 0 → t ≠ 0 := by grind -ring
  have leMN : n ≤ m := by omega
  have liftMN : t^(m + -n + 1) = t^(m + -n)*t := by
    simpa only [pow_one, Nat.cast_one] using TrigPower.shift t (m + -n) 1 (Or.inr (by omega))
  have joinMN : t^m = t^(m + -n) * t^(n + -1) * t := by
    by_cases ht : t=0
    · have hnn : ¬n<0 := fun hh => domN hh ht
      have hnpos : 0 < n := by omega
      have hmpos : m ≠ 0 := by omega
      simp [ht,zero_zpow _ hmpos]
    · rw [← zpow_add₀ ht, ← zpow_add_one₀ ht]; congr 1; omega
  generalize (env "a" + (env "b" * (t^n))) = Z at *
  simp only [intGuard2, zpow_one]
  have dom1 : (Fn.csc Z) ≠ 0 ∨ 0 ≤ (p + (-1)) := by nextDom
  have power1_1 : (Fn.csc Z)^p = (Fn.csc Z)^(p + (-1)) * (Fn.csc Z)^1 := by
    exact (congrArg (fun exponent : ℤ => (Fn.csc Z)^exponent)
      (show p = (p + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (Fn.csc Z) (p + (-1)) 1 dom1)
  try simp only [power1_1]
  generalize (Fn.csc Z)^(p + (-1)) = W1
  simp only [liftMN,joinMN]
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq Z
  generalize Real.sin Z = S at *
  generalize Real.cos Z = C at *
  field_simp [*]
  grobner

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
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.11 #3: rewriting as the same integral. -/
theorem rubi4311r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions
      rule3.body rule3.result
      rule3.integrals := by
  intro env _ t hF
  simp [rule3, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule3_fractional_real : rule3.HoldsF .real :=
  rubi4311r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  rubi4311r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.11 #13: rewriting as the same integral. -/
theorem rubi4311r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body rule17.result
      rule17.integrals := by
  intro env _ t hF
  simp [rule17, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule17_fractional_real : rule17.HoldsF .real :=
  rubi4311r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  rubi4311r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.11 #14: rewriting as the same integral. -/
theorem rubi4311r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions
      rule18.body rule18.result
      rule18.integrals := by
  intro env _ t hF
  simp [rule18, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule18_fractional_real : rule18.HoldsF .real :=
  rubi4311r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  rubi4311r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_3_1_2.listRule23
  _root_.OSR.Rubi.S4_3_10.rule5_listRule5
  _root_.OSR.Rubi.S4_3_1_1.rule1_listRule1
  _root_.OSR.Rubi.S4_3_1_1.rule12
  _root_.OSR.Rubi.S4_3_1_1.rule8
  _root_.OSR.Rubi.S4_3_2_1.rule8
  _root_.OSR.Rubi.S4_3_4_1.rule13
  _root_.OSR.Rubi.S4_3_4_1.rule3
  _root_.OSR.Rubi.S4_3_4_2.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule15_listRule15
  _root_.OSR.Rubi.S4_3_4_2.rule4
  _root_.OSR.Rubi.S4_3_1_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule23
  _root_.OSR.Rubi.S4_3_2_1.rule7
  _root_.OSR.Rubi.S4_3_4_1.rule12
  _root_.OSR.Rubi.S4_3_4_1.rule4
  _root_.OSR.Rubi.S4_3_4_2.rule14
  _root_.OSR.Rubi.S4_3_9.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule2
  _root_.OSR.Rubi.S4_3_9.rule16
  _root_.OSR.Rubi.S4_3_9.rule2
  _root_.OSR.Rubi.S4_3_9.rule15
  _root_.OSR.Rubi.S4_3_3_1.rule4
  _root_.OSR.Rubi.S4_3_9.rule21
  _root_.OSR.Rubi.S4_3_9.rule22
  _root_.OSR.Rubi.S4_3_4_2.rule7_listRule7
  _root_.OSR.Rubi.S4_3_11.rule23_listRule19
  _root_.OSR.Rubi.S4_3_11.rule24
  _root_.OSR.Rubi.S4_3_4_2.rule6_listRule6
  _root_.OSR.Rubi.S4_3_1_2.rule1
  _root_.OSR.Rubi.S4_3_2_1.rule24
  _root_.OSR.Rubi.S4_3_3_1.rule19_listRule18
  _root_.OSR.Rubi.S4_3_3_1.rule5
  _root_.OSR.Rubi.S4_3_4_1.rule14
  _root_.OSR.Rubi.S4_3_4_1.rule15
  _root_.OSR.Rubi.S4_3_4_2.rule3
  _root_.OSR.Rubi.S4_3_9.rule19
  _root_.OSR.Rubi.S4_3_1_2.rule23
  _root_.OSR.Rubi.S4_3_4_1.rule2
  _root_.OSR.Rubi.S4_3_4_1.rule1
  _root_.OSR.Rubi.S4_3_9.rule20
  _root_.OSR.Rubi.S4_3_2_3.rule5
  _root_.OSR.Toolkit.crossSum
  _root_.OSR.Rubi.S4_3_3_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule46
  _root_.OSR.Rubi.S4_3_2_1.rule49
  _root_.OSR.Rubi.S4_3_2_1.rule51
  _root_.OSR.Rubi.S4_3_3_1.rule18
  _root_.OSR.Rubi.S4_3_4_2.rule5
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_neg (u p : ℝ) (h : PowerExt.real.powDefined u p) :
    PowerExt.real.pow u p ≠ 0 ∧ PowerExt.real.pow u (-p) = (PowerExt.real.pow u p)⁻¹ ∧
      PowerExt.real.powDefined u (-p) := by
  change u ^ p ≠ 0 ∧ u ^ (-p) = (u ^ p)⁻¹ ∧ _
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨(Real.rpow_pos_of_pos h p).ne', Real.rpow_neg h.le p, Or.inl h⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨zpow_ne_zero k h, rfl, Or.inr ⟨h, -k, rfl⟩⟩

theorem complex_neg (u p : ℂ) (h : PowerExt.complex.powDefined u p) :
    PowerExt.complex.pow u p ≠ 0 ∧ PowerExt.complex.pow u (-p) = (PowerExt.complex.pow u p)⁻¹ ∧
      PowerExt.complex.powDefined u (-p) := by
  have hu := PowerCalc.complex.ne_zero _ _ h
  refine ⟨fun h0 => hu ((Complex.cpow_eq_zero_iff _ _).1 h0).1, Complex.cpow_neg _ _, ?_⟩
  exact h.elim Or.inl fun ⟨h1, k, hk⟩ => Or.inr ⟨h1, -k, by rw [hk]; push_cast; rfl⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_3_1_2.listRule23
  _root_.OSR.Rubi.S4_3_10.rule5_listRule5
  _root_.OSR.Rubi.S4_3_1_1.rule1_listRule1
  _root_.OSR.Rubi.S4_3_1_1.rule12
  _root_.OSR.Rubi.S4_3_1_1.rule8
  _root_.OSR.Rubi.S4_3_2_1.rule8
  _root_.OSR.Rubi.S4_3_4_1.rule13
  _root_.OSR.Rubi.S4_3_4_1.rule3
  _root_.OSR.Rubi.S4_3_4_2.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule15_listRule15
  _root_.OSR.Rubi.S4_3_4_2.rule4
  _root_.OSR.Rubi.S4_3_1_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule23
  _root_.OSR.Rubi.S4_3_2_1.rule7
  _root_.OSR.Rubi.S4_3_4_1.rule12
  _root_.OSR.Rubi.S4_3_4_1.rule4
  _root_.OSR.Rubi.S4_3_4_2.rule14
  _root_.OSR.Rubi.S4_3_9.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule2
  _root_.OSR.Rubi.S4_3_9.rule16
  _root_.OSR.Rubi.S4_3_9.rule2
  _root_.OSR.Rubi.S4_3_9.rule15
  _root_.OSR.Rubi.S4_3_3_1.rule4
  _root_.OSR.Rubi.S4_3_9.rule21
  _root_.OSR.Rubi.S4_3_9.rule22
  _root_.OSR.Rubi.S4_3_4_2.rule7_listRule7
  _root_.OSR.Rubi.S4_3_11.rule23_listRule19
  _root_.OSR.Rubi.S4_3_11.rule24
  _root_.OSR.Rubi.S4_3_4_2.rule6_listRule6
  _root_.OSR.Rubi.S4_3_1_2.rule1
  _root_.OSR.Rubi.S4_3_2_1.rule24
  _root_.OSR.Rubi.S4_3_3_1.rule19_listRule18
  _root_.OSR.Rubi.S4_3_3_1.rule5
  _root_.OSR.Rubi.S4_3_4_1.rule14
  _root_.OSR.Rubi.S4_3_4_1.rule15
  _root_.OSR.Rubi.S4_3_4_2.rule3
  _root_.OSR.Rubi.S4_3_9.rule19
  _root_.OSR.Rubi.S4_3_1_2.rule23
  _root_.OSR.Rubi.S4_3_4_1.rule2
  _root_.OSR.Rubi.S4_3_4_1.rule1
  _root_.OSR.Rubi.S4_3_9.rule20
  _root_.OSR.Rubi.S4_3_2_3.rule5
  _root_.OSR.Toolkit.crossSum
  _root_.OSR.Rubi.S4_3_3_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule46
  _root_.OSR.Rubi.S4_3_2_1.rule49
  _root_.OSR.Rubi.S4_3_2_1.rule51
  _root_.OSR.Rubi.S4_3_3_1.rule18
  _root_.OSR.Rubi.S4_3_4_2.rule5
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem real_cotdf (z : ℝ) (h : Interp.real.fnDefined .cot z) :
    Interp.real.fnDefined .csc z := h

theorem complex_cotdf (z : ℂ) (h : Interp.complex.fnDefined .cot z) :
    Interp.complex.fnDefined .csc z := h

theorem real_pinv (u p : ℝ) (k : ℤ) (h : PowerExt.real.powDefined u p) (hp : p * k = 1) :
    PowerExt.real.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rcases h with h | ⟨h, j, rfl⟩
  · rw [← Real.rpow_intCast, ← Real.rpow_mul h.le, hp, Real.rpow_one]
  · rw [Real.rpow_intCast, ← zpow_mul, show j * k = 1 by exact_mod_cast hp, zpow_one]

theorem complex_pinv (u p : ℂ) (k : ℤ) (h : PowerExt.complex.powDefined u p)
  (hp : p * k = 1) :
    PowerExt.complex.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rw [← Complex.cpow_mul_int, hp, Complex.cpow_one]

omit [CharZero 𝕜] in
/-- 4.3.11 #1: rewriting as another integral. -/
theorem r4311c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (pinv : ∀ u p (k : ℤ), P.powDefined u p → p * k = 1 → P.pow u p ^ k = u)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t)) :
    AntiderivSubstHoldsF I P "x" rule1.conditions rule1.body
      rule1.result rule1.integrals rule1.substs := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have hn0 : n ≠ 0 := hn.elim id (K.ne_zero _ _)
  have hN := (neg _ _ hb1.self_of_nhds).1
  have e1 : n⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have e2 := pinv t n k hb1.self_of_nhds (by rw [← hk]; exact mul_inv_cancel₀ hn0)
  have hd := hb2.self_of_nhds
  have ho := (opn c d (P.pow t n)).1 (hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.int_defined_nhds hN _⟩, ho.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.1)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_var hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real :=
  r4311c1_holdsF Interp.real PowerExt.real PowerCalc.real real_pinv real_neg Toolkit.real_trig_domains_open

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  r4311c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_pinv complex_neg
    Toolkit.complex_trig_domains_open

omit [CharZero 𝕜] in
/-- 4.3.11 #2: rewriting as another integral. -/
theorem r4311c2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (pinv : ∀ u p (k : ℤ), P.powDefined u p → p * k = 1 → P.pow u p ^ k = u)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t))
    (cotdf : ∀ z, I.fnDefined .cot z → I.fnDefined .csc z) :
    AntiderivSubstHoldsF I P "x" rule2.conditions rule2.body
      rule2.result rule2.integrals rule2.substs := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have hn0 : n ≠ 0 := hn.elim id (K.ne_zero _ _)
  have hN := (neg _ _ hb1.self_of_nhds).1
  have e1 : n⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have e2 := pinv t n k hb1.self_of_nhds (by rw [← hk]; exact mul_inv_cancel₀ hn0)
  have hd := hb2.self_of_nhds
  have ho := (opn c d (P.pow t n)).2 (cotdf _ hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.int_defined_nhds hN _⟩, ho.2.2.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.2.2)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_var hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem rule2_fractional_real : rule2.HoldsF .real :=
  r4311c2_holdsF Interp.real PowerExt.real PowerCalc.real real_pinv real_neg Toolkit.real_trig_domains_open real_cotdf

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  r4311c2_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_pinv complex_neg
    Toolkit.complex_trig_domains_open complex_cotdf

omit [CharZero 𝕜] in
/-- 4.3.11 #19: rewriting as another integral. -/
theorem rubi4311r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions
      rule23_nondegenerate.body
      rule23_nondegenerate.result rule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule23_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, rfl, ⟨hb, hn⟩, hp⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (a + b * P.pow x k) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (a + b * P.pow x k)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k + 1) := hb5.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.cos (a + b * P.pow t k) ≠ 0 := fun h => h40 (by simp [tri.2.1, h])
  have hd := (Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 a b (P.pow t k) h0).comp t
    (K.hasDerivAt_var hb2.self_of_nhds)
  refine ((((K.hasDerivAt_var hb6.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => I.fn .sec (a + b * P.pow v k)) hb4.self_of_nhds hd)).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ ht, K.pow_eq (p := m) (-k) ht (by push_cast; ring)]
  generalize P.pow (I.fn .sec (a + b * P.pow t k)) p = W
  have h3 := zpow_ne_zero k ht
  simp only [K.pow_int, K.pow_one, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize t ^ k = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
  rubi4311r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined
    Toolkit.real_cot_eq

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
  rubi4311r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_cot_eq

omit [CharZero 𝕜] in
/-- 4.3.11 #20: rewriting as another integral. -/
theorem rubi4311r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions
      rule24_nondegenerate.body
      rule24_nondegenerate.result rule24_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule24_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, rfl, ⟨hb, hn⟩, hp⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (a + b * P.pow x k) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (a + b * P.pow x k)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k + 1) := hb5.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.sin (a + b * P.pow t k) ≠ 0 := fun h => h40 (by simp [tri.2.2.1, h])
  have hd := (Toolkit.hasDerivAt_interp_csc_linear trig tri.2.2.1 a b (P.pow t k) h0).comp t
    (K.hasDerivAt_var hb2.self_of_nhds)
  refine ((((K.hasDerivAt_var hb6.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => I.fn .csc (a + b * P.pow v k)) hb4.self_of_nhds hd)).mul_const _).neg.add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ ht, K.pow_eq (p := m) (-k) ht (by push_cast; ring)]
  generalize P.pow (I.fn .csc (a + b * P.pow t k)) p = W
  have h3 := zpow_ne_zero k ht
  simp only [K.pow_int, K.pow_one, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize t ^ k = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real :=
  rubi4311r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined
    Toolkit.real_cot_eq

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF .complex :=
  rubi4311r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_cot_eq

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule4_fractional_real : rule4.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule4_fractional_complex : rule4.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule5_fractional_real : CRule.HoldsF rule5 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule5_fractional_complex : CRule.HoldsF rule5 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule6_fractional_real : CRule.HoldsF rule6 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule6_fractional_complex : CRule.HoldsF rule6 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule9.x rule9.conditions rule9.body rule9.result
      rule9.integrals rule9.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self))))) (.var rfl) (by decide))

theorem rule9_fractional_real : CRule.HoldsF rule9 .real :=
  rule9_substF PowerCalc.real PowerAlg.real

theorem rule9_fractional_complex : CRule.HoldsF rule9 .complex :=
  rule9_substF PowerCalc.complex PowerAlg.complex

theorem rule10_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule10.x rule10.conditions rule10.body rule10.result
      rule10.integrals rule10.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self))))) (.var rfl) (by decide))

theorem rule10_fractional_real : CRule.HoldsF rule10 .real :=
  rule10_substF PowerCalc.real PowerAlg.real

theorem rule10_fractional_complex : CRule.HoldsF rule10 .complex :=
  rule10_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_powerTanSquare_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11_powerTanSquare.conditions rule11_powerTanSquare.body
        rule11_powerTanSquare.result rule11_powerTanSquare.integrals := by
  refine L.reduction (derivative% rule11_powerTanSquare) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11_powerTanSquare, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹ * x) 1
      (-1) 1 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift₂ (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m * (P.pow x n)⁻¹) 1
      (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift₂ (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FnDeriv.tan L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.tan (c + d * X2) = X3 at *
  field_simp
  ring

theorem rule11_powerTanSquare_fractional_real : rule11_powerTanSquare.HoldsF .real :=
    rule11_powerTanSquare_reduction Laws.real

theorem rule11_powerTanSquare_fractional_complex : rule11_powerTanSquare.HoldsF .complex :=
    rule11_powerTanSquare_reduction Laws.complex

theorem rule11_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.reduction (derivative% rule11) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹ * x) 1
      (-1) 1 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift₂ (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m * (P.pow x n)⁻¹) 1
      (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift₂ (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FnDeriv.tan L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.tan (c + d * X2) = X3 at *
  field_simp
  ring

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_reduction Laws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_reduction Laws.complex

theorem rule12_reduction [CharZero 𝕜] (L : Laws I P) :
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
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹ * x) 1
      (-1) 1 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift₂ (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m * (P.pow x n)⁻¹) 1
      (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift₂ (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FnDeriv.cot L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .cot (c + d * X2) = X3 at *
  field_simp
  ring

theorem rule12_fractional_real : rule12.HoldsF .real := rule12_reduction Laws.real

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_reduction Laws.complex

end

end OSR.Rubi.S4_3_11

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_3_11.rule23_listRule19_fractional_complex : OSR.Rubi.S4_3_11.rule23_listRule19.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_3_11.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_3_11.rule23_listRule19, OSR.Rubi.S4_3_11.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_3_11.rule23_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_3_11.rule23_listRule19_fractional_real : OSR.Rubi.S4_3_11.rule23_listRule19.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_3_11.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_3_11.rule23_listRule19, OSR.Rubi.S4_3_11.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_3_11.rule23_nondegenerate_fractional_real

theorem OSR.Rubi.S4_3_11.rule23_listRule19_real : OSR.Rubi.S4_3_11.rule23_listRule19.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_3_11.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_3_11.rule23_listRule19, OSR.Rubi.S4_3_11.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule23_listRule19])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_3_11.rule23_nondegenerate_real

theorem OSR.Rubi.S4_3_11.rule24_fractional_complex : OSR.Rubi.S4_3_11.rule24.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_3_11.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_3_11.rule24, OSR.Rubi.S4_3_11.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule24])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_3_11.rule24_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_3_11.rule24_fractional_real : OSR.Rubi.S4_3_11.rule24.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_3_11.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_3_11.rule24, OSR.Rubi.S4_3_11.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule24])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_3_11.rule24_nondegenerate_fractional_real

theorem OSR.Rubi.S4_3_11.rule24_real : OSR.Rubi.S4_3_11.rule24.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_3_11.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_3_11.rule24, OSR.Rubi.S4_3_11.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule24])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_3_11.rule24])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_3_11.rule24_nondegenerate_real
