module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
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
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rubi.C4.S4_1_0_3.Stated
public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Rubi.C4.S4_1_1_2.Stated
public import OSR.Rubi.C4.S4_1_1_3.Stated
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
public import OSR.Toolkit.MonomialCarry
public import OSR.Toolkit.RealTrigRule
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_1_2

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem singleCosine_holds (C : Calc I) : rule22_primitive.HoldsIn I := by
  show AntiderivHoldsUnder I "x" rule22_primitive.conditions rule22_primitive.body rule22_primitive.result
  refine antideriv_open C _ _ ?_
  intro env hcs t hF
  have ep := hcs (.eq (.var "p") (.int 1)) (by simp [rule22_primitive])
  have hd := hcs (.ne Toolkit.Statements.denominator (.int 0)) (by simp [rule22_primitive])
  norm_num [Cond.Holds, Defined, eval, Toolkit.Statements.denominator, Toolkit.Statements.increment] at ep hd
  have one : I.toInt? (1 : 𝕜) = some 1 := (I.toInt?_eq _ _).mpr (by simp)
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rule22_primitive, Toolkit.Statements.cosine, Defined, eval, hm] at h
  norm_num [rule22_primitive, Toolkit.Statements.cosine, Toolkit.Statements.wave, Toolkit.Statements.angle, Toolkit.Statements.linearParts_affine, Defined, eval, ep, one, hm] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rule22_primitive, Toolkit.Statements.cosine, Toolkit.Statements.wave, Toolkit.Statements.angle, Toolkit.Statements.linearParts_affine, Toolkit.Statements.denominator, Toolkit.Statements.increment,
    Ok, d, Defined, eval, Expr.varList, ep, one, two, hm, Toolkit.affineTransfer_readNext hm]
  all_goals try solve | grind -ring
  obtain ⟨⟨hb, hf⟩, hm1⟩ := hd
  field_simp

theorem rule22_primitive_real : rule22_primitive.Holds .real :=
  singleCosine_holds Calc.real

theorem rule22_primitive_complex : rule22_primitive.Holds .complex :=
  singleCosine_holds Calc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_1_2_r25 with non-degeneracy conditions (numerically checked) -/
def rule25_nondegenerate : CRule where
  id := "integration.rubi_4_1_1_2_r25_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "p") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .gt (.int (-1)) (.var "p"),
    .or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m")),
    .or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m")),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18607
  description := "RUBI 4.1.1.2 #25"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:25" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#25"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule25_nondegenerate_real : rule25_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule25_nondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (rule25_nondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx1 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx2 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? (((p:ℝ) + 2) : ℝ) = some (p + 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx8 : intValue? ((p:ℝ) : ℝ) = some (p) :=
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
  have guard0 := hcs (rule25_nondegenerate.conditions[0]!) (by simp [rule25_nondegenerate])
  norm_num [rule25_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard0
  have guard1 := hcs (rule25_nondegenerate.conditions[1]!) (by simp [rule25_nondegenerate])
  norm_num [rule25_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard1
  have bound1 : 1 < m := by exact_mod_cast guard1
  have guard2 := hcs (rule25_nondegenerate.conditions[2]!) (by simp [rule25_nondegenerate])
  norm_num [rule25_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard2
  have bound2 : p < -1 := by exact_mod_cast guard2
  have guard5 := hcs (rule25_nondegenerate.conditions[5]!) (by simp [rule25_nondegenerate])
  norm_num [rule25_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rule25_nondegenerate, Defined, eval, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at h0
  repeat' casesm* _ ∧ _
  have sourceCos : p < 0 → env "g" ≠ 0 ∧ Real.cos (env "e"+env "f"*t) ≠ 0 := by assumption
  have cosNotZero := (sourceCos (by omega)).2
  have productNonzero := mul_ne_zero (sourceCos (by omega)).1 cosNotZero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule25_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "g" * (Real.cos (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ p := by grind -ring
  have power0_1 : (env "g" * (Real.cos (env "e" + (env "f" * t))))^(p + (1)) = (env "g" * (Real.cos (env "e" + (env "f" * t))))^p * (env "g" * (Real.cos (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "g" * (Real.cos (env "e" + (env "f" * t))))^exponent)
      (show (p + (1)) = p+(1:ℕ) by omega)).trans (TrigPower.shift (env "g" * (Real.cos (env "e" + (env "f" * t)))) p 1 dom0)
  have power0_2 : (env "g" * (Real.cos (env "e" + (env "f" * t))))^(p + (2)) = (env "g" * (Real.cos (env "e" + (env "f" * t))))^p * (env "g" * (Real.cos (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "g" * (Real.cos (env "e" + (env "f" * t))))^exponent)
      (show (p + (2)) = p+(2:ℕ) by omega)).trans (TrigPower.shift (env "g" * (Real.cos (env "e" + (env "f" * t)))) p 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "g" * (Real.cos (env "e" + (env "f" * t))))^p = W0
  have dom1 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by grind -ring
  have power1_1 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) (m + (-2)) 1 dom1)
  have power1_2 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) (m + (-2)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) = W1
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_1_2_r3_x with non-degeneracy conditions (numerically checked) -/
def rule3_xNondegenerate : CRule where
  id := "integration.rubi_4_1_1_2_r3_x_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.var "a") (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")))]
  independent := ["a", "b", "e", "f", "g", "p"]
  conditions := [.or (.int (.app2 .mul (.int 2) (.var "p"))) (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18306
  description := "RUBI 4.1.1.2 #3"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:3" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#3"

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

theorem rule3_xNondegenerate_real : rule3_xNondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule3_xNondegenerate.conditions rule3_xNondegenerate.body
    rule3_xNondegenerate.result rule3_xNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule3_xNondegenerate])
  have hn1_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "g" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc1
  have hn1_2 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc1
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_xNondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule3_xNondegenerate.body →
      (m < 0 → (env "g" * Real.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rule3_xNondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3_xNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule3_xNondegenerate, Defined, eval, recEnv, Interp.real, em1,
        Toolkit.intValue_real_neg_one] at h hn1_0 hn1_1 hn1_2 ⊢
    tauto
  · simp only [rule3_xNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m)) t :=
        by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule3_xNondegenerate.integrals.map (·.1)) Φ
        "x" w) rule3_xNondegenerate.result) =
            fun w => ((((-1) * env "b") *
            ((env "g" * Real.cos ((env "e" + (env "f" * w))))) ^ (m + 1)) *
            (((env "f" * env "g") * (env "p" + 1)))⁻¹) + env "a" * Φ "I1" w := by
      funext w
      simp [rule3_xNondegenerate, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule3_xNondegenerate.body =
        ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m) *
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) := by
      simp [rule3_xNondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "g" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((hasDerivAt_const t (((-1) * env "b"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) ((hasDerivAt_const t (env "g")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t ((((env "f" * env "g") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn1_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn1_2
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
      linear_combination
    · have hdm : (env "g" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ m =
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "g" * Real.cos ((env "e" + (env "f" * t))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m + 1) =
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "g" * Real.cos ((env "e" + (env "f" * t))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m + 2) =
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "g" * Real.cos ((env "e" + (env "f" * t))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination

theorem rule3_xNondegenerate_complex : rule3_xNondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule3_xNondegenerate.conditions rule3_xNondegenerate.body
    rule3_xNondegenerate.result rule3_xNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule3_xNondegenerate])
  have hn1_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "g" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc1
  have hn1_2 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc1
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_xNondegenerate, Defined, eval, Interp.complex, hkm] at h
  have em1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule3_xNondegenerate.body →
      (m < 0 → (env "g" * Complex.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rule3_xNondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3_xNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule3_xNondegenerate, Defined, eval, recEnv, Interp.complex, em1,
        Toolkit.intValue_complex_neg_one] at h hn1_0 hn1_1 hn1_2 ⊢
    tauto
  · simp only [rule3_xNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "g" *
        Complex.cos ((env "e" + (env "f" * t))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule3_xNondegenerate.integrals.map (·.1)) Φ
        "x" w) rule3_xNondegenerate.result) =
            fun w => ((((-1) * env "b") *
            ((env "g" * Complex.cos ((env "e" + (env "f" * w))))) ^ (m + 1)) *
            (((env "f" * env "g") * (env "p" + 1)))⁻¹) + env "a" * Φ "I1" w := by
      funext w
      simp [rule3_xNondegenerate, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule3_xNondegenerate.body =
        ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m) *
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) := by
      simp [rule3_xNondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "g" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((hasDerivAt_const t (((-1) * env "b"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) ((hasDerivAt_const t (env "g")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t ((((env "f" * env "g") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn1_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn1_2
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
      linear_combination
    · have hdm : (env "g" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ m =
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m + 1) =
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m + 2) =
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m - 1) = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination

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
open OSR OSR.Calculus

/-- `rubi4112r14` with the condition `f ≠ 0`. -/
def rule14_nondegenerate : CRule :=
  { rule14 with
    id := rule14.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ge (.int (-2)) (.var "m"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0),
    .or (.nint (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.ge (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #14: lowering `p` by 2 and raising `m` by 2. -/
theorem rubi4112r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions
      rule14_nondegenerate.body
        rule14_nondegenerate.result
      rule14_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule14_nondegenerate, rule14, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, hl1, hn1, -, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hd4.self_of_nhds
    (((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a + b * I.sin (e + f * t)) (m + 2) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 2 :=
    K.pow_shift hbb0 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (g * I.cos (e + f * t)) (p + (-1)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow (g * I.cos (e + f * t)) (p + (-2)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 2) = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + (-1)) = W3 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + (-2)) = W4 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W5 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : 2 * m + p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF
  .real :=
  rubi4112r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF
  .complex :=
  rubi4112r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4112r16` with the condition `f ≠ 0`. -/
def rule16_nondegenerate : CRule :=
  { rule16 with
    id := rule16.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "p") (.int 1),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #16: lowering `p` by 2. -/
theorem rubi4112r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule16_nondegenerate.conditions
      rule16_nondegenerate.body
        rule16_nondegenerate.result
      rule16_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule16_nondegenerate, rule16, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hi1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬p + -1 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.cos (e + f * t)) (p + (-1)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + (-2)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (g * I.cos (e + f * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + (-2)) = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : p + -1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF .real
  :=
  rubi4112r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule16_nondegenerate_fractional_complex : rule16_nondegenerate.HoldsF
  .complex :=
  rubi4112r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4112r5` with the conditions `f ≠ 0` and `m ≠ 0`. -/
def rule5_nondegenerate : CRule :=
  { rule5 with
    id := rule5.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0))] ++ [.ne (.var "f") (.int 0), .ne (.var
      "m") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #5: closed form. -/
theorem rubi4112r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body
        rule5_nondegenerate.result := by
  intro env hcs t hF
  simp [rule5_nondegenerate, rule5, CondF,
    DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, he2, -, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hd1.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hbb.self_of_nhds
    (((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 hp1
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  field_simp
  subst hz2
  grind

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi4112r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF
  .complex :=
  rubi4112r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4112r13` with the condition `f ≠ 0`. -/
def rule13_nondegenerate : CRule :=
  { rule13 with
    id := rule13.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "p") (.int 1),
    .or (.or (.gt (.var "m") (.int (-2))) (.eq (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0))) (.eq (.var "m") (.int (-2))),
    .or (.or (.gt (.var "m") (.int (-2))) (.eq (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0))) (.int (.var "p")),
    .ne (.app2 .add (.var "m") (.var "p")) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #13: lowering `p` by 2 and raising `m` by 1. -/
theorem rubi4112r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body
        rule13_nondegenerate.result
      rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, rule13, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hl2, -, -, hn1, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hd2.self_of_nhds
    (((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + (-1)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (g * I.cos (e + f * t)) (p + (-2)) = P.pow (g * I.cos (e + f * t)) p /
    (g * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + (-1)) = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + (-2)) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : m + p = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real
  :=
  rubi4112r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF
  .complex :=
  rubi4112r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4112r6` with the condition `f ≠ 0`. -/
def rule6_nondegenerate : CRule :=
  { rule6 with
    id := rule6.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0),
    .or (.nint (.var "m")) (.ge (.int 0) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #6: raising `m` by 1. -/
theorem rubi4112r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body
        rule6_nondegenerate.result
      rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, rule6, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1, -, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hbb.self_of_nhds
    (((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : 2 * m + p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi4112r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF
  .complex :=
  rubi4112r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4112r8` with the condition `f ≠ 0`. -/
def rule8_nondegenerate : CRule :=
  { rule8 with
    id := rule8.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.app2 .add (.var "m") (.var "p")) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #8: lowering `m` by 1. -/
theorem rubi4112r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body
        rule8_nondegenerate.result
      rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, rule8, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : m + p = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rubi4112r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF
  .complex :=
  rubi4112r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4112r15` with the condition `f ≠ 0`. -/
def rule15_nondegenerate : CRule :=
  { rule15 with
    id := rule15.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #15: raising `m` by 1. -/
theorem rubi4112r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions
      rule15_nondegenerate.body
        rule15_nondegenerate.result
      rule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule15_nondegenerate, rule15, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hbb.self_of_nhds
    (((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : 2 * m + p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real
  :=
  rubi4112r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF
  .complex :=
  rubi4112r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_0_1.rule2
  _root_.OSR.Rubi.S4_1_1_3.rule1_listRule1
  _root_.OSR.Rubi.S4_1_1_2.rule33
  _root_.OSR.Rubi.S4_1_0_2.rule17
  _root_.OSR.Rubi.S4_1_1_2.rule3_x
  _root_.OSR.Rubi.S4_1_1_2.rule25
  _root_.OSR.Rubi.S4_1_1_2.rule26
  _root_.OSR.Rubi.S4_1_1_3.rule24
  _root_.OSR.Rubi.S4_1_0_1.rule10
  _root_.OSR.Rubi.S4_1_0_1.rule7
  _root_.OSR.Rubi.S4_1_0_1.rule8
  _root_.OSR.Rubi.S4_1_0_1.rule9
  _root_.OSR.Rubi.S4_1_1_1.rule19
  _root_.OSR.Rubi.S4_1_1_1.rule26
  _root_.OSR.Rubi.S4_1_1_1.rule3
  _root_.OSR.Rubi.S4_1_1_1.rule4
  _root_.OSR.Rubi.S4_1_0_2.rule11
  _root_.OSR.Rubi.S4_1_0_2.rule20
  _root_.OSR.Rubi.S4_1_0_2.rule21
  _root_.OSR.Rubi.S4_1_0_2.rule22
  _root_.OSR.Rubi.S4_1_0_2.rule23
  _root_.OSR.Rubi.S4_1_0_2.rule24
  _root_.OSR.Rubi.S4_1_0_2.rule25
  _root_.OSR.Rubi.S4_1_1_1.rule34
  _root_.OSR.Rubi.S4_1_0_3.rule10
  _root_.OSR.Rubi.S4_1_0_3.rule7
  _root_.OSR.Rubi.S4_1_0_3.rule8
  _root_.OSR.Rubi.S4_1_0_3.rule9
  _root_.OSR.Rubi.S4_1_0_1.rule5
  _root_.OSR.Rubi.S4_1_0_1.rule6
  _root_.OSR.Rubi.S4_1_0_3.rule14
  _root_.OSR.Rubi.S4_1_1_3.rule23
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.1.2 #3: rewriting as another integral. -/
theorem rubi4112r3xNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule3_xNondegenerate.conditions
      rule3_xNondegenerate.body
      rule3_xNondegenerate.result rule3_xNondegenerate.integrals := by
  intro env hcs t hF
  simp [rule3_xNondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  clear trig
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hn3 hb10
  grind

theorem rule3_xNondegenerate_fractional_real : rule3_xNondegenerate.HoldsF .real :=
  rubi4112r3xNondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule3_xNondegenerate_fractional_complex : rule3_xNondegenerate.HoldsF .complex :=
  rubi4112r3xNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.1.2 #25: raising `p` by 2 and lowering `m` by 2. -/
theorem rubi4112r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule25_nondegenerate.conditions
      rule25_nondegenerate.body
      rule25_nondegenerate.result rule25_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule25_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, -, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb2m.self_of_nhds ((hs.const_mul _).const_add _))).mul
    ((hs.const_mul _).const_add _)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10, K.pow_add_neg_two _
    hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
  grind

theorem rule25_nondegenerate_fractional_real : rule25_nondegenerate.HoldsF .real :=
  rubi4112r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule25_nondegenerate_fractional_complex : rule25_nondegenerate.HoldsF .complex :=
  rubi4112r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule1_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule1.x rule1.conditions rule1.body rule1.result
      rule1.integrals rule1.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have he : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by simpa [evalF, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    have h0b : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    obtain ⟨jp, hp⟩ := odd_param K (m := "p") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0p : env "p" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.pow_int (z := 2 * jp + 1) K (.var
      (m := "b") (by decide) (by decide)) h0b (.var (m := "p") (by decide) (by decide)) hp) (.var (m
      := "f") (by decide) (by decide))) (mul_ne_zero (zpow_ne_zero _ h0b) h0f)))
    refine ⟨_, _, _, _, fr.line_scaled (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "p" (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.sin u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.sin
      w) hφ0) ▸ K.base_ne (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨trivial, hcos, (env "a" + env "b" * I.sin u), (env "b"), 1, hr0, h0b, one_ne_zero, by
      rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, -2 * jp, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jp : ℤ) = ((env "b") ^ (2 * jp + 1 : ℤ))⁻¹ * (env "b") ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0b]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.spot_of v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have g1 : (env "a" + (((-1 : ℤ) : 𝕜) * (env "b" * I.sin u))) = N.mon (-1) 2 2 0 := N.mon_of_mul
      ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination he)
      hq
    have g2 : (env "a" + (env "b" * I.sin u)) = N.mon 1 0 0 0 := N.mon_self ha
    have vg2 : evalF I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.sin w))) hφ).trans g2
    have vcos : evalF I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [Bases.mon,
      hc', mul_comm])
    exact Mono.congr (.right (.absorb (m := "p") K vcos hp (.shift (m := "m") (z := jp) K (.app2 _
      (S.var (by decide)) (.to_var (hT.trans hy.symm))) vg2 ⟨trivial, ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
      ((Fixed.inv K (.int 2) (by norm_num)) _ (.update (x := "x") (N := "I1") _)).1⟩⟩ (show (env "m"
      + ((env "p" + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) * P.pow (((2 : ℤ) : 𝕜)) ((-1 : ℤ) : 𝕜))) = env
      "m" + ((jp : ℤ) : 𝕜) from (by
          rw [hp]
          push_cast
          rw [K.pow_neg_one]
          ring))))
      (.pow K ⟨⟨trivial, ⟨trivial, trivial⟩⟩, g1⟩ (.half K (.add (S.int_var (m := "p") hp (by
      decide)) (.mul (.lit (-1)) (.lit 1))) (jp) (by ring)))) (by ring) (by ring) (by ring) (by ring)

theorem rule1_fractional_real : CRule.HoldsF rule1 .real :=
  rule1_substF PowerCalc.real FunCalc.real

theorem rule1_fractional_complex : CRule.HoldsF rule1 .complex :=
  rule1_substF PowerCalc.complex FunCalc.complex

theorem rule2_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule2.x rule2.conditions rule2.body rule2.result
      rule2.integrals rule2.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0b : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jp, hp⟩ := odd_param K (m := "p") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0p : env "p" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.pow_int (z := 2 * jp + 1) K (.var
      (m := "b") (by decide) (by decide)) h0b (.var (m := "p") (by decide) (by decide)) hp) (.var (m
      := "f") (by decide) (by decide))) (mul_ne_zero (zpow_ne_zero _ h0b) h0f)))
    refine ⟨_, _, _, _, fr.line_scaled (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "p" (by decide) hF
    refine ⟨trivial, hcos, 1, env "b", 1, one_ne_zero, h0b, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, -2 * jp, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jp : ℤ) = (env "b" ^ (2 * jp + 1 : ℤ))⁻¹ * env "b" ^ (1 : ℤ) from
      (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0b]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.spot_of v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 - (env "b" * I.sin u) ^ 2 = N.mon 0 2 2 0 := N.mon_of (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalF I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [Bases.mon,
      hc', mul_comm])
    exact Mono.congr (.right (.absorb (m := "p") K vcos hp (.of_agree (.pow (.app2 _ (S.var (by
      decide)) (.to_var (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K
      (.sub_square_var K hy (S.square (m := "b") K (by decide)) q1) (.half K (.add (S.int_var (m :=
      "p") hp (by decide)) (.mul (.lit (-1)) (.lit 1))) (jp) (by ring)))) (by ring) (by ring) (by
      ring) (by ring)

theorem rule2_fractional_real : CRule.HoldsF rule2 .real :=
  rule2_substF PowerCalc.real FunCalc.real

theorem rule2_fractional_complex : CRule.HoldsF rule2 .complex :=
  rule2_substF PowerCalc.complex FunCalc.complex

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule23_fractional_real : CRule.HoldsF rule23 .real :=
  trig_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hg₀ : env "g" ≠ 0 := value_ne_zero (e := .var "g") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have ha₀ : env "a" ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_int (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "a" ^ 2 * (env "g" * σ) ^ (env "p" + 1) * (env "f" * env "g" * (env "a" ^
      env "p" * env "a"))⁻¹, fun v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rule23, TrigPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := right_ne_zero_of_mul (hF.1.elim (fun h =>
      h.ne') fun h => h.1)
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.2
    obtain ⟨ha, x₂, x₃⟩ := RealRule.sum_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_pair x₁ x₃
    obtain ⟨q₀, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := RealRule.signed hg₀ hc s₁ s₃ hF.1
    have p₁ : |env "a" * Real.cos (env "e" + env "f" * v)| ^ env "p" = env "a" ^ env "p" * |Real.cos
      (env "e" + env "f" * v)| ^ env "p" := by
      rw [x₄, Real.mul_rpow ha.le (abs_nonneg _)]
    have p₂ := (Real.rpow_pos_of_pos ha (env "p")).ne'
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide), hE "g" (by decide) (by decide), hE "p" (by decide)
      (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [q₁, q₃, mul_assoc (env "f" * env "g"), RealRule.rpow_half_add_one x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      field_simp
    · rw [q₀, q₃, RealRule.rpow_shift x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -M * s₂

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
/-- A power of a product with a positive factor, where the power is defined. -/
theorem rpow_mul_pos {X y p : ℝ} (hy : 0 < y) (h : 0 < X * y ∨ ∃ k : ℤ, p = k) :
    (X * y) ^ p = X ^ p * y ^ p := by
  rcases h with h | ⟨k, rfl⟩
  · exact Real.mul_rpow (pos_of_mul_pos_left h hy.le).le hy.le
  · simp only [Real.rpow_intCast, mul_zpow]

/-- `(1 + s) ^ (q/2) (1 - s) ^ (q/2) = |c| ^ q` if `s ^ 2 + c ^ 2 = 1` and `c ≠ 0`. -/
theorem half_powers {s c q : ℝ} (h1 : 0 < 1 + s) (h2 : 0 < 1 + -s) (h : s ^ 2 + c ^ 2 = 1) :
    (1 + s) ^ (q * 2⁻¹) * (1 + -s) ^ (q * 2⁻¹) = |c| ^ q := by
  rw [← Real.mul_rpow h1.le h2.le, show (1 + s) * (1 + -s) = |c| ^ (2 : ℝ) by
    rw [Real.rpow_two, sq_abs]; linear_combination -h, ← Real.rpow_mul (abs_nonneg c)]
  congr 1
  ring

/-- RUBI 4.1.1.2 #22 over ℝ: `(g cos u) ^ (p + 1)/((1 - sin u) (1 + sin u)) ^ ((p + 1)/2)` is
locally constant. -/
theorem rule22_fractional_real : rule22.HoldsF .real := by
  intro env hcs t hF
  simp [rule22, substEnvF, substAtF, List.lookup, CondF, DefinedF, evalF,
    Interp.real, PowerExt.real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at *
  obtain ⟨⟨-, hab⟩, ⟨n, hn⟩, hg, hf, -, ha, hb, -⟩ := hcs
  obtain ⟨hP, -⟩ := hF
  have hmn : m = n := (intValue?_eq _ _).1 hn
  simp only [Real.rpow_neg_one]
  obtain ⟨k, hk⟩ : ∃ k, k = b * a⁻¹ := ⟨_, rfl⟩
  have hbk : b = a * k := by rw [hk]; field_simp
  have hk1 : k = 1 ∨ k = -1 := by
    have h : b ^ 2 = a ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact Or.inl (by rw [hk, h, mul_inv_cancel₀ ha])
    · exact Or.inr (by rw [hk, h, neg_mul, mul_inv_cancel₀ ha])
  rw [← hk]
  have hc : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 :=
    hP.mono fun v h => h.elim (fun h => right_ne_zero_of_mul h.ne') fun h => h.1.2
  have hs : ∀ v, Real.cos (e + f * v) ≠ 0 →
      0 < 1 + Real.sin (e + f * v) ∧ 0 < 1 + -Real.sin (e + f * v) := fun v h => by
    have h1 := Real.sin_sq_add_cos_sq (e + f * v)
    have h2 := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at h2
    have h3 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by linarith :
      Real.sin (e + f * v) ^ 2 < 1))
    constructor <;> linarith [h3.1, h3.2]
  have hks : 0 < 1 + k * Real.sin (e + f * t) ∧ 0 < 1 + -(k * Real.sin (e + f * t)) := by
    have := hs t hc.self_of_nhds
    rcases hk1 with h | h <;> rw [h] <;> constructor <;> linarith [this.1, this.2]
  have hq : ∀ v, 0 < g * Real.cos (e + f * v) ∨
      (¬g = 0 ∧ ¬Real.cos (e + f * v) = 0) ∧ (∃ k : ℤ, p = k) →
      0 < g * Real.cos (e + f * v) ∨ ∃ k : ℤ, p + 1 = k := fun v h =>
    h.imp_right fun ⟨_, k, hk⟩ => ⟨k + 1, by rw [hk]; push_cast; ring⟩
  obtain ⟨σ, hσ, hσv⟩ : ∃ σ : ℝ, σ * σ = 1 ∧
      ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) = σ * |Real.cos (e + f * v)| := by
    have hcont : ContinuousAt (fun v => Real.cos (e + f * v)) t := by fun_prop
    rcases lt_or_gt_of_ne hc.self_of_nhds with h | h
    · exact ⟨-1, by norm_num, (hcont.eventually_lt_const h).mono fun v h => by
        rw [abs_of_neg h]; ring⟩
    · exact ⟨1, by norm_num, (hcont.eventually_const_lt h).mono fun v h => by
        rw [abs_of_pos h]; ring⟩
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul (hσ ▸ one_ne_zero)
  have hpow : ∀ v, Real.cos (e + f * v) = σ * |Real.cos (e + f * v)| →
      Real.cos (e + f * v) ≠ 0 → ∀ q : ℝ, (0 < g * Real.cos (e + f * v) ∨ ∃ k : ℤ, q = k) →
      (g * Real.cos (e + f * v)) ^ q = (g * σ) ^ q * |Real.cos (e + f * v)| ^ q :=
    fun v h h0 q hq => by
      have e1 : g * Real.cos (e + f * v) = g * σ * |Real.cos (e + f * v)| := by
        rw [mul_assoc, ← h]
      rw [e1] at hq ⊢
      exact rpow_mul_pos (abs_pos.2 h0) hq
  refine ⟨⟨⟨Or.inr (Or.inr ⟨ha, -1, by simp⟩), ?_⟩, Or.inr (Or.inr ⟨ha, -1, by simp⟩), ?_⟩,
    fun Φ hΦ => ⟨⟨⟨Or.inr ⟨ha, n, hmn⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · exact ((by fun_prop : ContinuousAt (fun x => 1 + k * x) _).eventually_const_lt hks.1).mono
      fun _ => Or.inl
  · exact ((by fun_prop : ContinuousAt (fun x => k * x) _).eventually_lt_const
      (by linarith [hks.2])).mono fun _ => Or.inl
  · filter_upwards [hP, hc] with v h h0
    exact (hq v h).imp_right fun h => ⟨⟨hg, h0⟩, h⟩
  · exact hc.mono fun v h => Or.inl (hs v h).1
  · exact hc.mono fun v h => Or.inl (by linarith [(hs v h).2])
  · refine hc.mono fun v h => Or.inr (Or.inr ⟨⟨⟨⟨hf, hg⟩, ?_⟩, ?_⟩, -1, by simp⟩)
    · exact (Real.rpow_pos_of_pos (hs v h).1 _).ne'
    · exact (Real.rpow_pos_of_pos (hs v h).2 _).ne'
  have hK : ∀ᶠ v in 𝓝 t, a ^ m * (g * Real.cos (e + f * v)) ^ (p + 1) *
      (f * g * (1 + Real.sin (e + f * v)) ^ ((p + 1) * 2⁻¹) *
        (1 + -Real.sin (e + f * v)) ^ ((p + 1) * 2⁻¹))⁻¹ =
      a ^ m * (g * σ) ^ (p + 1) * (f * g)⁻¹ := by
    filter_upwards [hP, hc, hσv] with v h h0 h1
    rw [hpow v h1 h0 _ (hq v h), mul_assoc (f * g),
      half_powers (hs v h0).1 (hs v h0).2 (Real.sin_sq_add_cos_sq _)]
    have := (Real.rpow_pos_of_pos (abs_pos.2 h0) (p + 1)).ne'
    field_simp
  have hu : HasDerivAt (fun v => Real.sin (e + f * v)) (Real.cos (e + f * t) * f) t := by
    have h : HasDerivAt (fun v => e + f * v) f t := by
      simpa using ((hasDerivAt_id t).const_mul f).const_add e
    exact h.sin
  refine (((hΦ.comp t hu).const_mul _).congr_of_eventuallyEq
    (hK.mono fun v h => congrArg (· * Φ "I1" (Real.sin (e + f * v))) h)).congr_deriv ?_
  have h0 := hc.self_of_nhds
  have h1 := hσv.self_of_nhds
  have h2 := hP.self_of_nhds
  have e1 := hpow t h1 h0 p (h2.imp_right fun h => h.2)
  have hy := abs_pos.2 h0
  have e2 : |Real.cos (e + f * t)| ^ p =
      |Real.cos (e + f * t)| ^ (p + -1) * |Real.cos (e + f * t)| := by
    rw [← Real.rpow_add_one hy.ne']; congr 1; ring
  have e3 : (1 + k * Real.sin (e + f * t)) ^ ((p + -1) * 2⁻¹) *
      (1 + -(k * Real.sin (e + f * t))) ^ ((p + -1) * 2⁻¹) = |Real.cos (e + f * t)| ^ (p + -1) :=
    half_powers hks.1 hks.2 (by
      have := Real.sin_sq_add_cos_sq (e + f * t)
      rcases hk1 with h | h <;> rw [h] <;> linear_combination this)
  have e4 : (a + b * Real.sin (e + f * t)) ^ m =
      a ^ m * (1 + k * Real.sin (e + f * t)) ^ m := by
    rw [hbk, show a + a * k * Real.sin (e + f * t) = a * (1 + k * Real.sin (e + f * t)) by ring]
    exact rpow_mul_pos hks.1 (Or.inr ⟨n, hmn⟩)
  rw [Real.rpow_add hks.1, mul_assoc ((1 + k * Real.sin (e + f * t)) ^ m), e3, e1, e2, e4,
    Real.rpow_add_one (mul_ne_zero hg hσ0)]
  generalize |Real.cos (e + f * t)| ^ (p + -1) = Y, (g * σ) ^ p = W, a ^ m = A,
    (1 + k * Real.sin (e + f * t)) ^ m = U
  generalize |Real.cos (e + f * t)| = y at h1
  rw [h1]
  field_simp
  linear_combination (A * W * U * Y * y) * hσ

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule9` where the denominators of the result are not zero. -/
def rule9_nondegenerate : CRule := {rule9 with
  id := rule9.id ++ "_nondegenerate"
  conditions := rule9.conditions ++ [.ne (.app2 .add (.var "p") (.int 1)) (.int 0)]}

theorem rule9_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
        rule9_nondegenerate.result rule9_nondegenerate.integrals := by
  refine L.reduction (derivative% rule9_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9_nondegenerate, rule9, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨hq1, Hg1, Ho1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : p = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H8 (by push_cast; ring)
  have hz1 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := hz1
  have hp1 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) - 1 / 2) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * (a + b * I.sin
      (e + f * x))⁻¹)) (k1 - 1) H8
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos
      (e + f * x)) ((k2 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hz2 : (a + b * I.sin (e + f * x)) ^ (k1 - 2) = (a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (e + f * x)) ^ (k1 - 2) = (a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ 2)⁻¹ := hz2
  have hp4 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) - 1 / 2 + -1) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * ((a + b * I.sin
      (e + f * x)) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + 2) (r := P.pow (g * I.cos
      (e + f * x)) ((k2 : 𝕜) / 2) * (g * I.cos (e + f * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) - 1 / 2 + -1 * 1) (r :=
      I.root (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * ((a + b * I.sin
      (e + f * x)) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨⟨hp2.1, hp1.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H2)) (H1))
      (H6)⟩, mul_ne_zero (pow_ne_zero _ (H1)) (H6)⟩, ?_⟩
  refine eq_of_relation ((P.pow (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.sin
      (e + f * x)) ^ k1 * I.root (a + b * I.sin (e + f * x)) 2 * (2 * a ^ 2 * (k1 : 𝕜) + a ^ 2 *
      (k2 : 𝕜) + a ^ 2 - 2 * b ^ 2 * (k1 : 𝕜) + b ^ 2)) / (a * ((k2 : 𝕜) + 2) * (a + b * I.sin
      (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.sin
      (e + f * x)) ^ k1 * I.root (a + b * I.sin (e + f * x)) 2 * (2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + I.sin (e + f * x) ^ 2 * (k2 : 𝕜) + I.sin (e + f * x) ^ 2 - 2 * (k1 : 𝕜) + 1))) /
      (a * ((k2 : 𝕜) + 2) * (a + b * I.sin (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  rw [show (k2 : 𝕜) + 2 = 2 * ((k2 : 𝕜) / 2 + 1) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) ((k2 : 𝕜) / 2) = X3 at *
  generalize I.root (a + b * X2) 2 = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : (k2 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
    rule9_nondegenerate_reduction Laws.real

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
    rule9_nondegenerate_reduction Laws.complex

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
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨hq1, Ho1, Ho2, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : p = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos
      (e + f * x)) ((k2 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + 2) (r := P.pow (g * I.cos
      (e + f * x)) ((k2 : 𝕜) / 2) * (g * I.cos (e + f * x)) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : (k2 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : f * g * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show f * g * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * f * g * ((k2 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H1)) (hn1)
  have hn3 : g ^ 2 * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show g ^ 2 * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * ((k2 : 𝕜) + 2) * g ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H1)
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (g * I.cos
      (e + f * x)) ((k2 : 𝕜) / 2) * b ^ 2) / (a + b * I.sin (e + f * x)) ^ 2) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (g * I.cos
      (e + f * x)) ((k2 : 𝕜) / 2))) / (a + b * I.sin (e + f * x)) ^ 2) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) ((k2 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k1 : 𝕜) / 2) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : (k2 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_reduction Laws.real .real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_reduction Laws.complex .complex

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
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨hq1, Hg1, H1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : p = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos
      (e + f * x)) ((k2 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H7, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H1)⟩, H1⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (g * I.cos
      (e + f * x)) ((k2 : 𝕜) / 2) * b ^ 2 * ((k1 : 𝕜) - 2))) / (((k1 : 𝕜) + (k2 : 𝕜)) *
      (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (g * I.cos
      (e + f * x)) ((k2 : 𝕜) / 2) * ((k1 : 𝕜) - 2)) / (((k1 : 𝕜) + (k2 : 𝕜)) * (a + b * I.sin
      (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  rw [show (k1 : 𝕜) + (k2 : 𝕜) = 2 * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) ((k2 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k1 : 𝕜) / 2) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule12_fractional_real : rule12.HoldsF .real := rule12_reduction Laws.real

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_reduction Laws.complex

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hn1 := L.of_root_ne H6 H7
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.half_pow (v := g * I.cos (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (g * I.cos
      (e + f * x)) 2 * (g * I.cos (e + f * x))) 1 H5
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨H6, hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H5))⟩, ⟨⟨⟨⟨hr1, H6⟩, mul_ne_zero (H4) (H2)⟩,
      mul_ne_zero (by norm_num) (H3)⟩, fun _ => (L.pow.ne_zero _ _ H5), fun _ => hn1⟩, ?_⟩
  refine eq_of_relation ((-(g * I.root (g * I.cos (e + f * x)) 2 * (2 * a + 2 * b * I.sin
      (e + f * x) - I.root (a + b * I.sin (e + f * x)) 2 ^ 2))) / (2 * I.cos (e + f * x) * I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_relation ((g * (2 * a * b * I.sin (e + f * x) ^ 2 - 2 * a * b - a * I.sin
      (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 ^ 2 + 2 * b ^ 2 * I.sin
      (e + f * x) ^ 3 - 2 * b ^ 2 * I.sin (e + f * x) - 2 * b * I.sin (e + f * x) ^ 2 * I.root
      (a + b * I.sin (e + f * x)) 2 ^ 2 + b * I.root (a + b * I.sin (e + f * x)) 2 ^ 2)) /
      (2 * b * I.cos (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.cos
      (e + f * x)) 2 * (a + b * I.sin (e + f * x)))) hs1 ?_
  have hs2 := L.root_sq _ H6
  refine eq_of_relation ((-(g ^ 2 * (a ^ 2 * I.sin (e + f * x) + 2 * a * b * I.sin
      (e + f * x) ^ 2 - 2 * a * b - b ^ 2 * I.sin (e + f * x)))) / (2 * a * b * I.root
      (a + b * I.sin (e + f * x)) 2 * I.root (g * I.cos (e + f * x)) 2 * (a + b * I.sin
      (e + f * x)))) hs2 ?_
  refine eq_of_relation ((-(g ^ 2 * I.sin (e + f * x))) / (2 * a * b * I.root (a + b * I.sin
      (e + f * x)) 2 * I.root (g * I.cos (e + f * x)) 2)) hq1 ?_
  have hn3 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination g * h)
  have hx1 : I.root (g * I.cos (e + f * x)) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H5))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize I.root (g * X2) 2 = X3 at *
  generalize I.root (a + b * X1) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_reduction Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_reduction Laws.complex

theorem rule20_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.reduction (derivative% rule20) rfl (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H5, H6, H7⟩ := hF
  have hn1 := L.of_root_ne H6 H7
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos
      (e + f * x)) ((k1 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 (L.root_pow _ _ H6 hn1)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹ + -1) (r := I.root
      (a + b * I.sin (e + f * x)) 2) 0 (L.root_pow _ _ H6 hn1)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : (k1 : 𝕜) - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : f * g * (2 * ((k1 : 𝕜) / 2) + -1 * 1) * (I.root (a + b * I.sin (e + f * x)) 2 *
      (a + b * I.sin (e + f * x))) ≠ 0 := by
    rw [show f * g * (2 * ((k1 : 𝕜) / 2) + -1 * 1) * (I.root (a + b * I.sin (e + f * x)) 2 *
        (a + b * I.sin (e + f * x))) = ((k1 : 𝕜) - 1) * f * g * I.root (a + b * I.sin
        (e + f * x)) 2 * (a + b * I.sin (e + f * x)) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn2) (H2)) (H1)) (H7)) (hn1)
  have hn4 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨H5, Or.inr hp2.1, mul_ne_zero (H7) (hn1)⟩, ⟨⟨hp1.1, Or.inr hp2.1, hn3⟩, hn4⟩, ?_⟩
  refine eq_of_relation ((3 * P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2) * b ^ 2) /
      (((k1 : 𝕜) - 1) * I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ 2))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation (((-1) * 3 * P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2)) /
      (((k1 : 𝕜) - 1) * I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin
      (e + f * x)) ^ 2)) hq1 ?_
  rw [show (k1 : 𝕜) - 1 = 2 * ((k1 : 𝕜) / 2) + -1 * 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) ((k1 : 𝕜) / 2) = X3 at *
  generalize I.root (a + b * X1) 2 = X4 at *
  generalize eD1 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule20_fractional_real : rule20.HoldsF .real := rule20_reduction Laws.real .real

theorem rule20_fractional_complex : rule20.HoldsF .complex := rule20_reduction Laws.complex .complex

theorem rule21_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.reduction (derivative% rule21) rfl (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H5, H6, H7⟩ := hF
  have hn1 := L.of_root_ne H6 H7
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos
      (e + f * x)) ((k1 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 2) (r := P.pow (g * I.cos
      (e + f * x)) ((k1 : 𝕜) / 2) * (g * I.cos (e + f * x)) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 (L.root_pow _ _ H6 hn1)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : a * f * g * ((k1 : 𝕜) / 2 + 1) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show a * f * g * ((k1 : 𝕜) / 2 + 1) * I.root (a + b * I.sin (e + f * x)) 2 =
        (1 / 2) * a * f * g * I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H2))
        (H1)) (H7)) (hn2)
  have hn4 : 2 * g ^ 2 * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * g ^ 2 * ((k1 : 𝕜) / 2 + 1) = ((k1 : 𝕜) + 2) * g ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (hn2) (pow_ne_zero _ H1)
  refine ⟨⟨hp3.1, Or.inr hp4.1, mul_ne_zero (H7) (hn1)⟩, ⟨⟨⟨hp1.1, H6, hn3⟩, hn4⟩, fun _ => hn1⟩,
      ?_⟩
  refine eq_of_relation ((P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2) * (a ^ 2 *
      (k1 : 𝕜) + a ^ 2 + b ^ 2)) / (a * I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 2) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2) * (I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + I.sin (e + f * x) ^ 2 + 1))) / (a * I.root (a + b * I.sin (e + f * x)) 2 *
      ((k1 : 𝕜) + 2) * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hn5 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) ((k1 : 𝕜) / 2) = X3 at *
  generalize I.root (a + b * X1) 2 = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_reduction Laws.real .real

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_reduction Laws.complex .complex

theorem rule24_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.reduction (derivative% rule24) rfl (by decide) fun env hc x hF => ?_
  simp only [rule24, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H1, Hg1, Ho1, Ho2, -, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := g * I.cos (e + f * x)) (e := p + 2) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : f * g * (p + 1) ≠ 0 := by
    rw [show f * g * (p + 1) = f * g * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : g ^ 2 * (p + 1) ≠ 0 := by
    rw [show g ^ 2 * (p + 1) = (p + 1) * g ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H8⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation (P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos (e + f * x)) p)
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (a + b * X2) m = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule24_fractional_real : rule24.HoldsF .real := rule24_reduction Laws.real .real

theorem rule24_fractional_complex : rule24.HoldsF .complex := rule24_reduction Laws.complex .complex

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
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = 1 - 2 * m := by linear_combination hq2
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (1 - 2 * m) + 1) (r := P.pow (g * I.cos
      (e + f * x)) (1 - 2 * m) * (g * I.cos (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (1 - 2 * m) + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) (1 - 2 * m)) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : f * g * (m + -1 * 1) ≠ 0 := by
    rw [show f * g * (m + -1 * 1) = (m - 1) * f * g by ring]
    exact mul_ne_zero (mul_ne_zero ((sub_ne_zero.2 H1)) (H3)) (H2)
  refine ⟨⟨⟨hp1.1, hp2.1⟩, hn1⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos (e + f * x))
      (1 - 2 * m) * b ^ 2) / (a + b * I.sin (e + f * x)) ^ 2) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos (e + f * x))
      (1 - 2 * m))) / (a + b * I.sin (e + f * x)) ^ 2) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn2 : m + -1 * 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) m = X3 at *
  generalize P.pow (g * X1) (1 - 2 * m) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : m + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule7_fractional_real : rule7.HoldsF .real := (rule7_reduction Laws.real).noIntegrals

theorem rule7_fractional_complex : rule7.HoldsF .complex := (rule7_reduction
    Laws.complex).noIntegrals

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_x_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4_x.conditions rule4_x.body rule4_x.result rule4_x.integrals :=
        by
  refine L.reduction (derivative% rule4_x) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4_x, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a + -1 * b * I.sin (e + f * x) = a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_shift (n := k1) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : g ^ (-(2 * k1)) = ((g ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H1 (-2) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := a * g⁻¹) (e := 2 * (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * ((g ^ k1) ^ 2)⁻¹)
      (2 * k1) (mul_ne_zero (H3) (inv_ne_zero (H1)))
      (by push_cast; ring) (by
      rw [show a * g⁻¹ = a * g ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, ← zpow_mul g, show (-1 : ℤ) *
            (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination g * h)
  have hz3 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_shift (n := k1) H1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (g * I.cos (e + f * x)) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2 := by
    rw [show g * I.cos (e + f * x) = I.cos (e + f * x) * g by ring, mul_zpow, hz3, hz4]
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + p) (r := P.pow (g * I.cos
      (e + f * x)) p * ((I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2)) 1 (2 * k1) H6 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn2 : a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ ≠ 0 := by
    rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = (a ^ 2 * I.cos
        (e + f * x) ^ 2) / ((a + b * I.sin (e + f * x))) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ H3) (pow_ne_zero _ hn1)) ((L.pow.ne_zero _ _ H7))
  have hz5 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹) (e :=
      (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.cos (e + f * x) ^ k1) ^ 2 * ((a + b * I.sin
      (e + f * x)) ^ k1)⁻¹) k1 (hn2)
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (I.cos (e + f * x)), ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz3, hz5])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp3.1, hp4.1, mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H3)))
      (pow_ne_zero _ ((zpow_ne_zero k1 hn1)))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H7))))⟩, ⟨H1, hp2.1⟩, ?_⟩
  have hx2 : (a + b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize (a + b * X2) ^ k1 = X4 at *
  generalize a ^ k1 = X5 at *
  generalize g ^ k1 = X6 at *
  generalize X1 ^ k1 = X7 at *
  field_simp <;> ring

theorem rule4_x_fractional_real : rule4_x.HoldsF .real := rule4_x_reduction Laws.real

theorem rule4_x_fractional_complex : rule4_x.HoldsF .complex := rule4_x_reduction Laws.complex

end

end OSR.Rubi.S4_1_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_1_2.rule13_fractional_complex : OSR.Rubi.S4_1_1_2.rule13.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_2.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule13, OSR.Rubi.S4_1_1_2.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule13_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_2.rule13_fractional_real : OSR.Rubi.S4_1_1_2.rule13.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_2.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule13, OSR.Rubi.S4_1_1_2.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule13_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_2.rule14_fractional_complex : OSR.Rubi.S4_1_1_2.rule14.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_2.rule14_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule14, OSR.Rubi.S4_1_1_2.rule14_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule14_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_2.rule14_fractional_real : OSR.Rubi.S4_1_1_2.rule14.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_2.rule14_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule14, OSR.Rubi.S4_1_1_2.rule14_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule14_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_2.rule15_fractional_complex : OSR.Rubi.S4_1_1_2.rule15.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_2.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule15, OSR.Rubi.S4_1_1_2.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule15_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_2.rule15_fractional_real : OSR.Rubi.S4_1_1_2.rule15.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_2.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule15, OSR.Rubi.S4_1_1_2.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule15_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_2.rule16_fractional_complex : OSR.Rubi.S4_1_1_2.rule16.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_2.rule16_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule16, OSR.Rubi.S4_1_1_2.rule16_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule16_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_2.rule16_fractional_real : OSR.Rubi.S4_1_1_2.rule16.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_2.rule16_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule16, OSR.Rubi.S4_1_1_2.rule16_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule16_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_2.rule25_fractional_complex : OSR.Rubi.S4_1_1_2.rule25.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_2.rule25_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_1_2.rule25, OSR.Rubi.S4_1_1_2.rule25_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      have h1 := h (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_1_2.rule25_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_2.rule25_fractional_real : OSR.Rubi.S4_1_1_2.rule25.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_2.rule25_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_1_2.rule25, OSR.Rubi.S4_1_1_2.rule25_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      have h1 := h (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_1_2.rule25_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_2.rule25_real : OSR.Rubi.S4_1_1_2.rule25.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_2.rule25_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_1_2.rule25, OSR.Rubi.S4_1_1_2.rule25_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      have h1 := h (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_1_2.rule25])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_1_2.rule25_nondegenerate_real

theorem OSR.Rubi.S4_1_1_2.rule5_fractional_complex : OSR.Rubi.S4_1_1_2.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_2.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule5, OSR.Rubi.S4_1_1_2.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_2.rule5_fractional_real : OSR.Rubi.S4_1_1_2.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_2.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule5, OSR.Rubi.S4_1_1_2.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_2.rule6_fractional_complex : OSR.Rubi.S4_1_1_2.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_2.rule6_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule6, OSR.Rubi.S4_1_1_2.rule6_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_2.rule6_fractional_real : OSR.Rubi.S4_1_1_2.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_2.rule6_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule6, OSR.Rubi.S4_1_1_2.rule6_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_2.rule8_fractional_complex : OSR.Rubi.S4_1_1_2.rule8.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_2.rule8_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule8, OSR.Rubi.S4_1_1_2.rule8_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule8_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_2.rule8_fractional_real : OSR.Rubi.S4_1_1_2.rule8.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_2.rule8_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_2.rule8, OSR.Rubi.S4_1_1_2.rule8_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_2.rule8_nondegenerate_fractional_real
