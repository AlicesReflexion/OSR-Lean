module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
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
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_6.Lemmas
public import OSR.Rubi.C4.S4_1_6.Stated
public import OSR.Rubi.C6.S6_7_8.Proofs2
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_6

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

noncomputable def env_rubi_4_1_6_r26 : String → ℂ := (fun _ => 0)

/-- complex: counterexample at x=1 with env = (fun s => 0). The source conditions hold and the integrand is defined near x=1. The proposed primitive is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r26_refuted_complex). -/
theorem rule32_counterexample_complex : ¬ rule32.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r26 (1)
  · cnorm rule32 env_rubi_4_1_6_r26
  · source_complex_near rule32 env_rubi_4_1_6_r26
  · cnorm rule32 env_rubi_4_1_6_r26

noncomputable def env_rubi_4_1_6_r36 : String → ℂ := (fun s => if s = "a" then (-3 : ℂ) else 0)

/-- complex: counterexample at x=1 with a=-3, other parameters 0. The source conditions hold and the integrand is defined near x=1. The proposed primitive is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r36_refuted_complex). -/
theorem rule42_counterexample_complex : ¬ rule42.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r36 (1)
  · cnorm rule42 env_rubi_4_1_6_r36
  · source_complex_near rule42 env_rubi_4_1_6_r36
  · cnorm rule42 env_rubi_4_1_6_r36

noncomputable def env_rubi_4_1_6_r22 : String → ℂ := (fun s => if s = "A" then ((1 : ℂ) / 2) else if s = "b" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with A=((1 : ℂ) / 2), b=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r22_refuted_complex). -/
theorem rule28_counterexample_complex : ¬ rule28.Holds .complex := by
  apply SourceComplex.badRec rule28 rfl env_rubi_4_1_6_r22 (1)
  · intro i hi
    simp only [rule28, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule28 env_rubi_4_1_6_r22
  · source_complex_near rule28 env_rubi_4_1_6_r22
  · intro Φ
    cnorm rule28 env_rubi_4_1_6_r22

noncomputable def env_rubi_4_1_6_r37 : String → ℂ := (fun s => if s = "a" then (-3 : ℂ) else 0)

/-- complex: counterexample at x=1 with a=-3, other parameters 0. The source conditions hold and the integrand is defined near x=1. The proposed primitive is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r37_refuted_complex). -/
theorem rule43_counterexample_complex : ¬ rule43.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r37 (1)
  · cnorm rule43 env_rubi_4_1_6_r37
  · source_complex_near rule43 env_rubi_4_1_6_r37
  · cnorm rule43 env_rubi_4_1_6_r37

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem nearNonzero {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])

theorem realNonzero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
  intro hz
  exact h (by simp [hz])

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
       all_goals first | (apply _root_.OSR.Rubi.S4_1_6.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

noncomputable def env_rubi_4_1_6_r27 : String → ℂ := (fun s => if s = "A" then (4 : ℂ) else if s = "a" then (-1 : ℂ) else if s = "c" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with A=4, a=-1, c=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r27_refuted_complex). -/
theorem rule33_counterexample_complex : ¬ rule33.Holds .complex := by
  apply SourceComplex.badRec rule33 rfl env_rubi_4_1_6_r27 (1)
  · intro i hi
    simp only [rule33, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule33 env_rubi_4_1_6_r27
  · source_complex_near rule33 env_rubi_4_1_6_r27
  · intro Φ
    cnorm rule33 env_rubi_4_1_6_r27

noncomputable def env_rubi_4_1_6_r25 : String → ℂ := (fun _ => 0)

/-- complex: counterexample at x=1 with env = (fun s => 0). The source conditions hold and the integrand is defined near x=1. The proposed primitive is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r25_refuted_complex). -/
theorem rule31_counterexample_complex : ¬ rule31.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r25 (1)
  · cnorm rule31 env_rubi_4_1_6_r25
  · source_complex_near rule31 env_rubi_4_1_6_r25
  · cnorm rule31 env_rubi_4_1_6_r25

noncomputable def env_rubi_4_1_6_r30 : String → ℂ := (fun s => if s = "b" then (-3 : ℂ) else 0)

/-- complex: counterexample at x=1 with b=-3, other parameters 0. The source conditions hold and the integrand is defined near x=1. The proposed primitive is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r30_refuted_complex). -/
theorem rule36_counterexample_complex : ¬ rule36.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r30 (1)
  · cnorm rule36 env_rubi_4_1_6_r30
  · source_complex_near rule36 env_rubi_4_1_6_r30
  · cnorm rule36 env_rubi_4_1_6_r30

noncomputable def env_rubi_4_1_6_r35 : String → ℂ := (fun s => if s = "b" then (-1 : ℂ) else 0)

/-- complex: counterexample at x=1 with b=-1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The proposed primitive is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r35_refuted_complex). -/
theorem rule41_counterexample_complex : ¬ rule41.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r35 (1)
  · cnorm rule41 env_rubi_4_1_6_r35
  · source_complex_near rule41 env_rubi_4_1_6_r35
  · cnorm rule41 env_rubi_4_1_6_r35

noncomputable def env_rubi_4_1_6_r40 : String → ℂ := (fun s => if s = "A" then (1 : ℂ) else if s = "a" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with A=1, a=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r40_refuted_complex). -/
theorem rule46_counterexample_complex : ¬ rule46.Holds .complex := by
  apply SourceComplex.badRec rule46 rfl env_rubi_4_1_6_r40 (1)
  · intro i hi
    simp only [rule46, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule46 env_rubi_4_1_6_r40
  · source_complex_near rule46 env_rubi_4_1_6_r40
  · intro Φ
    cnorm rule46 env_rubi_4_1_6_r40

noncomputable def env_rubi_4_1_6_r23 : String → ℂ := (fun s => if s = "A" then ((1 : ℂ) / 2) else if s = "b" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with A=((1 : ℂ) / 2), b=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r23_refuted_complex). -/
theorem rule29_counterexample_complex : ¬ rule29.Holds .complex := by
  apply SourceComplex.badRec rule29 rfl env_rubi_4_1_6_r23 (1)
  · intro i hi
    simp only [rule29, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule29 env_rubi_4_1_6_r23
  · source_complex_near rule29 env_rubi_4_1_6_r23
  · intro Φ
    cnorm rule29 env_rubi_4_1_6_r23

noncomputable def env_rubi_4_1_6_r28 : String → ℂ := (fun s => if s = "A" then (4 : ℂ) else if s = "a" then (-3 : ℂ) else if s = "c" then (3 : ℂ) else 0)

/-- complex: counterexample at x=1 with A=4, a=-3, c=3, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r28_refuted_complex). -/
theorem rule34_counterexample_complex : ¬ rule34.Holds .complex := by
  apply SourceComplex.badRec rule34 rfl env_rubi_4_1_6_r28 (1)
  · intro i hi
    simp only [rule34, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule34 env_rubi_4_1_6_r28
  · source_complex_near rule34 env_rubi_4_1_6_r28
  · intro Φ
    cnorm rule34 env_rubi_4_1_6_r28

noncomputable def env_rubi_4_1_6_r38 : String → ℂ := (fun s => if s = "A" then (-1 : ℂ) else if s = "a" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with A=-1, a=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r38_refuted_complex). -/
theorem rule44_counterexample_complex : ¬ rule44.Holds .complex := by
  apply SourceComplex.badRec rule44 rfl env_rubi_4_1_6_r38 (1)
  · intro i hi
    simp only [rule44, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule44 env_rubi_4_1_6_r38
  · source_complex_near rule44 env_rubi_4_1_6_r38
  · intro Φ
    cnorm rule44 env_rubi_4_1_6_r38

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

noncomputable def env_rubi_4_1_6_r24 : String → ℂ := (fun s => if s = "A" then (-2 : ℂ) else 0)

/-- complex: counterexample at x=1 with A=-2, other parameters 0. The source conditions hold and the integrand is defined near x=1. The proposed primitive is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r24_refuted_complex). -/
theorem rule30_counterexample_complex : ¬ rule30.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_6_r24 (1)
  · cnorm rule30 env_rubi_4_1_6_r24
  · source_complex_near rule30 env_rubi_4_1_6_r24
  · cnorm rule30 env_rubi_4_1_6_r24

noncomputable def env_rubi_4_1_6_r29 : String → ℂ := (fun s => if s = "A" then (4 : ℂ) else if s = "a" then (-3 : ℂ) else if s = "c" then (3 : ℂ) else 0)

/-- complex: counterexample at x=1 with A=4, a=-3, c=3, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r29_refuted_complex). -/
theorem rule35_counterexample_complex : ¬ rule35.Holds .complex := by
  apply SourceComplex.badRec rule35 rfl env_rubi_4_1_6_r29 (1)
  · intro i hi
    simp only [rule35, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule35 env_rubi_4_1_6_r29
  · source_complex_near rule35 env_rubi_4_1_6_r29
  · intro Φ
    cnorm rule35 env_rubi_4_1_6_r29

noncomputable def env_rubi_4_1_6_r39 : String → ℂ := (fun s => if s = "A" then (1 : ℂ) else if s = "a" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with A=1, a=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_6_r39_refuted_complex). -/
theorem rule45_counterexample_complex : ¬ rule45.Holds .complex := by
  apply SourceComplex.badRec rule45 rfl env_rubi_4_1_6_r39 (1)
  · intro i hi
    simp only [rule45, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule45 env_rubi_4_1_6_r39
  · source_complex_near rule45 env_rubi_4_1_6_r39
  · intro Φ
    cnorm rule45 env_rubi_4_1_6_r39

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rule28_nondegenerate : CRule :=
  { rule28 with
    id := rule28.id ++ "_nondegenerate"
    conditions := rule28.conditions ++ [slopeGuard,transverse22] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- A zero logarithm coefficient still requires a positive argument in the real interpreter. -/
theorem rule28_nondegenerate_counterexample_real : ¬ rule28_nondegenerate.Holds .real := by
  apply Toolkit.badRec rule28_nondegenerate rfl sample 0
  · intro j hj
    simp only [rule28_nondegenerate,rule28,List.mem_singleton] at hj
    subst j
    rfl
  · norm_num [rule28_nondegenerate,rule28,slopeGuard,transverse22, sample, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards with w
    have hc := Real.cos_le_one w
    have nz : -2 + Real.cos w ≠ 0 := by linarith
    norm_num [rule28_nondegenerate,rule28,slopeGuard,transverse22, sample, Cond.Holds, Defined, eval, Interp.real,nz]
  · intro Φ
    norm_num [rule28_nondegenerate,rule28,slopeGuard,transverse22, sample, Cond.Holds, Defined, eval, Interp.real,recEnv]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_6_r34 with non-degeneracy conditions (numerically checked) -/
def rule40_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r34_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int 2))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13137
  description := "RUBI 4.1.6 #34"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:34" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#34"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rule40_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule40_nondegenerate_complex : rule40_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule40_nondegenerate.conditions rule40_nondegenerate.body rule40_nondegenerate.result rule40_nondegenerate.integrals
  have hm1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using Interp.toInt?_cast Interp.complex (-1)
  have hm2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using Interp.toInt?_cast Interp.complex (-2)
  have h2 : Interp.complex.toInt? (2 : ℂ) = some 2 := by simpa using Interp.toInt?_cast Interp.complex 2
  have hm11 : Interp.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.complex.toInt? (1 : ℂ) = some 1 := by simpa using Interp.toInt?_cast Interp.complex 1
  have hn3 : Interp.complex.toInt? (3 : ℂ) = some 3 := by simpa using Interp.toInt?_cast Interp.complex 3
  have hn21 : Interp.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : Interp.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using Interp.toInt?_cast Interp.complex 0
  have hn4 : Interp.complex.toInt? (4 : ℂ) = some 4 := by simpa using Interp.toInt?_cast Interp.complex 4
  have hn5 : Interp.complex.toInt? (5 : ℂ) = some 5 := by simpa using Interp.toInt?_cast Interp.complex 5
  have hn6 : Interp.complex.toInt? (6 : ℂ) = some 6 := by simpa using Interp.toInt?_cast Interp.complex 6
  have hn7 : Interp.complex.toInt? (7 : ℂ) = some 7 := by simpa using Interp.toInt?_cast Interp.complex 7
  have hn8 : Interp.complex.toInt? (8 : ℂ) = some 8 := by simpa using Interp.toInt?_cast Interp.complex 8
  have hmm3 : Interp.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using Interp.toInt?_cast Interp.complex (-3)
  have hmm4 : Interp.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using Interp.toInt?_cast Interp.complex (-4)
  have hmm5 : Interp.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using Interp.toInt?_cast Interp.complex (-5)
  have hmm6 : Interp.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using Interp.toInt?_cast Interp.complex (-6)
  have dln : ∀ z : ℂ, Interp.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, Interp.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rule40_nondegenerate.integrals[0]!).2) ((rule40_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule40_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule40_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule40_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.var "b") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule40_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule40_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule40_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule40_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule40_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule40_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule40_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule40_nondegenerate, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) (((-1) * (Complex.sin (env "d" + (env "e" * t)))) / ((Real.sqrt ((env "a" + (env "b" * (Complex.cos (env "d" + (env "e" * t))))) + (env "c" * (Complex.sin (env "d" + (env "e" * t)))))) * env "b")) * hc0 + (((-1) * env "B") / ((Real.sqrt ((env "a" + (env "b" * (Complex.cos (env "d" + (env "e" * t))))) + (env "c" * (Complex.sin (env "d" + (env "e" * t)))))) * env "b")) * (Real.sq_sqrt (show (0 : ℂ) ≤ ((env "a" + (env "b" * (Complex.cos (env "d" + (env "e" * t))))) + (env "c" * (Complex.sin (env "d" + (env "e" * t))))) by first | positivity | assumption | exact le_of_lt (by assumption))); field_simp; ring1)
    | (field_simp
       grind)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx22.rubi416r34_counterexample_complex). -/
theorem rule40_counterexample_complex : ¬ rule40.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule40.conditions rule40.body rule40.result rule40.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "B" then (-2 : ℂ) else if s = "a" then ((1 : ℂ) / 2) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "B" then (-2 : ℂ) else if s = "a" then ((1 : ℂ) / 2) else 0) (1 : ℂ) rule40.body (by simp [rule40, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule40, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule40.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "B" then (-2 : ℂ) else if s = "a" then ((1 : ℂ) / 2) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule40, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule40, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule40, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx19.rubi416r31_counterexample_complex). -/
theorem rule37_counterexample_complex : ¬ rule37.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule37.conditions rule37.body rule37.result rule37.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (1 : ℂ) else if s = "n" then (3 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (1 : ℂ) else if s = "n" then (3 : ℂ) else 0) (1 : ℂ) rule37.body (by simp [rule37, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule37, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule37.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then (1 : ℂ) else if s = "n" then (3 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule37, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule37, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule37, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx20.rubi416r32_counterexample_complex). -/
theorem rule38_counterexample_complex : ¬ rule38.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule38.conditions rule38.body rule38.result rule38.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (-3 : ℂ) else if s = "n" then (4 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (-3 : ℂ) else if s = "n" then (4 : ℂ) else 0) (1 : ℂ) rule38.body (by simp [rule38, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule38, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule38.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then (-3 : ℂ) else if s = "n" then (4 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule38, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule38, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule38, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx20.rubi416r42_counterexample_complex). -/
theorem rule48_counterexample_complex : ¬ rule48.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule48.conditions rule48.body rule48.result rule48.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℂ) else if s = "n" then (-3 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (1 : ℂ) else if s = "n" then (-3 : ℂ) else 0) (1 : ℂ) rule48.body (by simp [rule48, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule48, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule48.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (1 : ℂ) else if s = "n" then (-3 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule48, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule48, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule48, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx21.rubi416r33_counterexample_complex). -/
theorem rule39_counterexample_complex : ¬ rule39.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule39.conditions rule39.body rule39.result rule39.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (-3 : ℂ) else if s = "n" then (4 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (-3 : ℂ) else if s = "n" then (4 : ℂ) else 0) (1 : ℂ) rule39.body (by simp [rule39, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule39, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule39.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then (-3 : ℂ) else if s = "n" then (4 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule39, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule39, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule39, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx21.rubi416r43_counterexample_complex). -/
theorem rule49_counterexample_complex : ¬ rule49.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule49.conditions rule49.body rule49.result rule49.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℂ) else if s = "n" then (-3 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (1 : ℂ) else if s = "n" then (-3 : ℂ) else 0) (1 : ℂ) rule49.body (by simp [rule49, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule49, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule49.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (1 : ℂ) else if s = "n" then (-3 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule49, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule49, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule49, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
set_option maxHeartbeats 800000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rule42_nondegenerate : CRule :=
  { rule42 with
    id := rule42.id ++ "_nondegenerate"
    conditions := rule42.conditions ++ [.ne (.var "e") (.int 0)] }

theorem rule42_nondegenerate_complex : rule42_nondegenerate.Holds .complex := by
  apply antideriv_open Calc.complex rule42.body rule42.result
  intro env guards t source
  have g0 := guards _ (show rule42.conditions[0]! ∈ rule42_nondegenerate.conditions by simp [rule42_nondegenerate,rule42])
  have g1 := guards _ (show rule42.conditions[1]! ∈ rule42_nondegenerate.conditions by simp [rule42_nondegenerate,rule42])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rule42_nondegenerate])
  have hb := source.self_of_nhds
  normalise [rule42,rule42_nondegenerate,Defined,Cond.Holds,eval,Interp.complex] at g0 g1 he hb
  have circle := Complex.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [rule42,Ok,Expr.varList,Defined,eval,Interp.complex, g0, he,hb]
  · normalise [rule42,Defined,eval,Interp.complex,g0,he,hb]
  · normalise [rule42,eval,d,Interp.complex]
    generalize hs : Complex.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Complex.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner

theorem rule42_nondegenerate_real : rule42_nondegenerate.Holds .real := by
  apply antideriv_open Calc.real rule42.body rule42.result
  intro env guards t source
  have g0 := guards _ (show rule42.conditions[0]! ∈ rule42_nondegenerate.conditions by simp [rule42_nondegenerate,rule42])
  have g1 := guards _ (show rule42.conditions[1]! ∈ rule42_nondegenerate.conditions by simp [rule42_nondegenerate,rule42])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rule42_nondegenerate])
  have hb := source.self_of_nhds
  normalise [rule42,rule42_nondegenerate,Defined,Cond.Holds,eval,Interp.real] at g0 g1 he hb
  have circle := Real.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [rule42,Ok,Expr.varList,Defined,eval,Interp.real, g0, he,hb]
  · normalise [rule42,Defined,eval,Interp.real,g0,he,hb]
  · normalise [rule42,eval,d,Interp.real]
    generalize hs : Real.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Real.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner

def rule43_nondegenerate : CRule :=
  { rule43 with
    id := rule43.id ++ "_nondegenerate"
    conditions := rule43.conditions ++ [.ne (.var "e") (.int 0)] }

theorem rule43_nondegenerate_complex : rule43_nondegenerate.Holds .complex := by
  apply antideriv_open Calc.complex rule43.body rule43.result
  intro env guards t source
  have g0 := guards _ (show rule43.conditions[0]! ∈ rule43_nondegenerate.conditions by simp [rule43_nondegenerate,rule43])
  have g1 := guards _ (show rule43.conditions[1]! ∈ rule43_nondegenerate.conditions by simp [rule43_nondegenerate,rule43])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rule43_nondegenerate])
  have hb := source.self_of_nhds
  normalise [rule43,rule43_nondegenerate,Defined,Cond.Holds,eval,Interp.complex] at g0 g1 he hb
  have circle := Complex.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [rule43,Ok,Expr.varList,Defined,eval,Interp.complex, g0, he,hb]
  · normalise [rule43,Defined,eval,Interp.complex,g0,he,hb]
  · normalise [rule43,eval,d,Interp.complex]
    generalize hs : Complex.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Complex.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner

theorem rule43_nondegenerate_real : rule43_nondegenerate.Holds .real := by
  apply antideriv_open Calc.real rule43.body rule43.result
  intro env guards t source
  have g0 := guards _ (show rule43.conditions[0]! ∈ rule43_nondegenerate.conditions by simp [rule43_nondegenerate,rule43])
  have g1 := guards _ (show rule43.conditions[1]! ∈ rule43_nondegenerate.conditions by simp [rule43_nondegenerate,rule43])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rule43_nondegenerate])
  have hb := source.self_of_nhds
  normalise [rule43,rule43_nondegenerate,Defined,Cond.Holds,eval,Interp.real] at g0 g1 he hb
  have circle := Real.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [rule43,Ok,Expr.varList,Defined,eval,Interp.real, g0, he,hb]
  · normalise [rule43,Defined,eval,Interp.real,g0,he,hb]
  · normalise [rule43,eval,d,Interp.real]
    generalize hs : Real.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Real.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule50_source_real : rule50_source.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand Interp.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  normalise [rule50_source, Defined, eval, Interp.real, i1, i2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  exact Toolkit.cancel_reciprocal_denominator _ _ _ _ _ hw.1 hw.2

theorem rule51_source_real : rule51_source.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand Interp.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  normalise [rule51_source, Defined, eval, Interp.real, i1, i2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  exact Toolkit.cancel_reciprocal_denominator _ _ _ _ _ hw.1 hw.2

theorem rule52_source_real : rule52_source.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand Interp.real
  intro env guards w hw
  have g := guards _ (show rule52_source.conditions[0]! ∈ rule52_source.conditions by simp [rule52_source])
  normalise [rule52_source,Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨n, hn⟩ := g
  normalise [rule52_source,Defined,eval,Interp.real, hn, Fn.csc, Fn.sec, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let u := Real.cos (env "d" + env "e" * w)
  let v := Real.sin (env "d" + env "e" * w)
  have hu : u ≠ 0 := hw.2.1
  have factor : b + a*u + c*v = u*(a + b*u⁻¹ + c*(v/u)) := by field_simp; ring
  change (n < 0 → b+a*u+c*v ≠ 0) ∧ u^n*(a+b*u⁻¹+c*(v/u))^n = (b+a*u+c*v)^n
  rw [factor, mul_zpow]
  exact ⟨fun h => mul_ne_zero hu (hw.2.2 h), rfl⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule28_nondegenerate_complex : rule28_nondegenerate.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show rule28.conditions[0]! ∈ rule28_nondegenerate.conditions by simp [rule28_nondegenerate,rule28])
  have he := guards slopeGuard (by simp [rule28_nondegenerate])
  have hg := guards transverse22 (by simp [rule28_nondegenerate])
  normalise [rule28_nondegenerate,rule28,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,_root_.OSR.Handoff.SourceLogProjection.Helpers.add,_root_.OSR.Handoff.SourceLogProjection.Helpers.mul,_root_.OSR.Handoff.SourceLogProjection.Helpers.v] at g0 he hg
  have product : env "b"*env "C" = 0 := mul_eq_zero.mpr hg
  let D (z : ℂ) := env "a"+env "b"*Complex.cos (env "d"+env "e"*z)+env "c"*Complex.sin (env "d"+env "e"*z)
  let N := env "b"^2+env "c"^2
  let P := env "c"*env "C"
  let K := (env "A"*N - env "a"*P)*N⁻¹
  have dom : ∀ᶠ z in 𝓝 t, D z ≠ 0 := by
    filter_upwards [source] with z hz
    normalise [rule28_nondegenerate,rule28,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,_root_.OSR.Handoff.SourceLogProjection.Helpers.add,_root_.OSR.Handoff.SourceLogProjection.Helpers.mul,_root_.OSR.Handoff.SourceLogProjection.Helpers.v,D] at hz ⊢
    exact hz
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rule28_nondegenerate,rule28,List.mem_singleton] at hi
    subst i
    filter_upwards [dom] with z hz
    normalise [Defined,eval,Interp.complex,D] at hz ⊢
    exact hz
  · filter_upwards [dom] with z hz
    normalise [rule28_nondegenerate,rule28,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,_root_.OSR.Handoff.SourceLogProjection.Helpers.add,_root_.OSR.Handoff.SourceLogProjection.Helpers.mul,_root_.OSR.Handoff.SourceLogProjection.Helpers.v,recEnv,D,g0,he] at hz ⊢
    exact hz
  · have prim := slopes ("I1",rule28.integrals[0]!.2) (by simp [rule28_nondegenerate,rule28])
    normalise [rule28_nondegenerate,rule28,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,_root_.OSR.Handoff.SourceLogProjection.Helpers.add,_root_.OSR.Handoff.SourceLogProjection.Helpers.mul,_root_.OSR.Handoff.SourceLogProjection.Helpers.v] at prim
    have du := (((((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).const_mul P).mul_const (env "e"*N)⁻¹)
    have deriv := du.add (prim.const_mul K)
    have hD := dom.self_of_nhds
    normalise [rule28_nondegenerate,rule28,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,_root_.OSR.Handoff.SourceLogProjection.Helpers.add,_root_.OSR.Handoff.SourceLogProjection.Helpers.mul,_root_.OSR.Handoff.SourceLogProjection.Helpers.v,recEnv, hg]
    convert deriv using 1
    · funext z
      normalise [K,P,N,Pi.add_apply,product,mul_inv_rev,neg_mul]
      ring
      simp
    · dsimp [K,P,N,D] at *
      generalize hc : Complex.cos (env "d"+env "e"*t) = C at *
      generalize hs : Complex.sin (env "d"+env "e"*t) = S at *
      generalize hd : env "a"+env "b"*C+env "c"*S = Q at hD ⊢
      generalize hn : env "b"^2+env "c"^2 = NN at g0 ⊢
      field_simp [g0,he,hD]
      grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_6_r24 with non-degeneracy conditions (numerically checked) -/
def rule30_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r24_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "A", "B", "C", "n"]
  conditions := [.ne (.var "n") (.int (-1)),
    .eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 13135
  description := "RUBI 4.1.6 #24"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:24" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#24"

/-- integration.rubi_4_1_6_r25 with non-degeneracy conditions (numerically checked) -/
def rule31_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r25_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "C")) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "A", "C", "n"]
  conditions := [.ne (.var "n") (.int (-1)),
    .eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12908
  description := "RUBI 4.1.6 #25"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:25" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#25"

/-- integration.rubi_4_1_6_r26 with non-degeneracy conditions (numerically checked) -/
def rule32_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r26_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:26"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.ne (.var "n") (.int (-1)),
    .eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12677
  description := "RUBI 4.1.6 #26"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:26" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#26"

/-- integration.rubi_4_1_6_r27 with non-degeneracy conditions (numerically checked) -/
def rule33_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r27_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "C", "n"]
  conditions := [.ne (.var "n") (.int (-1)),
    .eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12818
  description := "RUBI 4.1.6 #27"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:27" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#27"

/-- integration.rubi_4_1_6_r28 with non-degeneracy conditions (numerically checked) -/
def rule34_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r28_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "C")) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "A", "C", "n"]
  conditions := [.ne (.var "n") (.int (-1)),
    .eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 13049
  description := "RUBI 4.1.6 #28"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:28" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#28"

/-- integration.rubi_4_1_6_r29 with non-degeneracy conditions (numerically checked) -/
def rule35_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r29_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.ne (.var "n") (.int (-1)),
    .eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 13136
  description := "RUBI 4.1.6 #29"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:29" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#29"

/-- integration.rubi_4_1_6_r30 with non-degeneracy conditions (numerically checked) -/
def rule36_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r30_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:30"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int (-1))))
  independent := ["b", "c", "d", "e", "B", "C", "n"]
  conditions := [.ne (.var "n") (.int (-1)),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int 0)]
  priority := 12909
  description := "RUBI 4.1.6 #30"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:30" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#30"

/-- integration.rubi_4_1_6_r31 with non-degeneracy conditions (numerically checked) -/
def rule37_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r31_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C")))) (.var "n")) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.pow (.var "c") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "C")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "C")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "C", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12678
  description := "RUBI 4.1.6 #31"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:31" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#31"

/-- integration.rubi_4_1_6_r32 with non-degeneracy conditions (numerically checked) -/
def rule38_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r32_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "C")) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "C")) (.var "n")) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "C")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "C")) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "A", "C", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12819
  description := "RUBI 4.1.6 #32"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:32" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#32"

/-- integration.rubi_4_1_6_r33 with non-degeneracy conditions (numerically checked) -/
def rule39_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r33_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 13050
  description := "RUBI 4.1.6 #33"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:33" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#33"

/-- integration.rubi_4_1_6_r41 with non-degeneracy conditions (numerically checked) -/
def rule47_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r41_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "a") (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "A")))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "A"))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C")))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.app2 .add (.app2 .mul (.var "a") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "A")))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.app2 .add (.app2 .mul (.var "a") (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "A")))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "C", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)]
  priority := 13404
  description := "RUBI 4.1.6 #41"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:41" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#41"

/-- integration.rubi_4_1_6_r42 with non-degeneracy conditions (numerically checked) -/
def rule48_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r42_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "C")) (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "A"))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "b") (.var "A")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "n") (.int 2))) (.var "b")) (.var "A")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.app2 .add (.app2 .mul (.var "a") (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "A")))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "A", "C", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)]
  priority := 12821
  description := "RUBI 4.1.6 #42"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:42" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#42"

/-- integration.rubi_4_1_6_r43 with non-degeneracy conditions (numerically checked) -/
def rule49_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r43_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "B")) (.app2 .mul (.app2 .mul (.var "c") (.var "A")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "A"))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.app2 .add (.app2 .mul (.var "a") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "A")))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "n") (.int 2))) (.var "c")) (.var "A")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)]
  priority := 13052
  description := "RUBI 4.1.6 #43"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:43" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#43"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with every metavariable 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r26_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule32_counterexample_real : ¬ rule32.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule32.conditions rule32.body rule32.result
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivHoldsUnder (fun s => 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule32, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule32, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num)) ?_
  · simp [rule32, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule32, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

/-- counterexample: at b = 1, n = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r31_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule37_counterexample_real : ¬ rule37.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule37.conditions rule37.body rule37.result rule37.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (1 : ℝ) else if s = "n" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule37, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule37, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule37.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then (1 : ℝ) else if s = "n" then (3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule37, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule37, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule37, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at a = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r36_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule42_counterexample_real : ¬ rule42.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule42.conditions rule42.body rule42.result
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivHoldsUnder (fun s => if s = "a" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule42, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule42, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num)) ?_
  · simp [rule42, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule42, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at A = 1/2, b = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r22_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule28_counterexample_real : ¬ rule28.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule28.conditions rule28.body rule28.result rule28.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "A" then ((1 : ℝ) / 2) else if s = "b" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule28, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule28, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule28.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then ((1 : ℝ) / 2) else if s = "b" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule28, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule28, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at A = 4, a = -1, c = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r27_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule33_counterexample_real : ¬ rule33.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule33.conditions rule33.body rule33.result rule33.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "A" then (4 : ℝ) else if s = "a" then (-1 : ℝ) else if s = "c" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule33, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule33, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule33.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then (4 : ℝ) else if s = "a" then (-1 : ℝ) else if s = "c" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule33, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule33, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule33, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at b = -3, n = 4 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r32_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule38_counterexample_real : ¬ rule38.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule38.conditions rule38.body rule38.result rule38.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (-3 : ℝ) else if s = "n" then (4 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule38, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule38, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule38.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then (-3 : ℝ) else if s = "n" then (4 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule38, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule38, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule38, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at a = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r37_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule43_counterexample_real : ¬ rule43.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule43.conditions rule43.body rule43.result
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivHoldsUnder (fun s => if s = "a" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule43, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule43, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num)) ?_
  · simp [rule43, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule43, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

/-- counterexample: at a = 1, n = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r42_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule48_counterexample_real : ¬ rule48.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule48.conditions rule48.body rule48.result rule48.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℝ) else if s = "n" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule48, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule48, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule48.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (1 : ℝ) else if s = "n" then (-3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule48, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule48, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule48, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: with every metavariable 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r25_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule31_counterexample_real : ¬ rule31.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule31.conditions rule31.body rule31.result
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivHoldsUnder (fun s => 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule31, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule31, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num)) ?_
  · simp [rule31, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule31, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

/-- counterexample: at b = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r30_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule36_counterexample_real : ¬ rule36.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule36.conditions rule36.body rule36.result
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivHoldsUnder (fun s => if s = "b" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule36, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule36, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num)) ?_
  · simp [rule36, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule36, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

/-- counterexample: at b = -1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r35_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule41_counterexample_real : ¬ rule41.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule41.conditions rule41.body rule41.result
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivHoldsUnder (fun s => if s = "b" then (-1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule41, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule41, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num)) ?_
  · simp [rule41, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule41, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

/-- counterexample: at A = 1, a = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r40_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule46_counterexample_real : ¬ rule46.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule46.conditions rule46.body rule46.result rule46.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "A" then (1 : ℝ) else if s = "a" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule46, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule46, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule46.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then (1 : ℝ) else if s = "a" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule46, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule46, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule46, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at A = 1/2, b = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r23_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule29_counterexample_real : ¬ rule29.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule29.conditions rule29.body rule29.result rule29.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "A" then ((1 : ℝ) / 2) else if s = "b" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule29, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule29, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule29.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then ((1 : ℝ) / 2) else if s = "b" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule29, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule29, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule29, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at A = 4, a = -3, c = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r28_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule34_counterexample_real : ¬ rule34.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule34.conditions rule34.body rule34.result rule34.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "A" then (4 : ℝ) else if s = "a" then (-3 : ℝ) else if s = "c" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule34, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule34, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule34.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then (4 : ℝ) else if s = "a" then (-3 : ℝ) else if s = "c" then (3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule34, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule34, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at b = -3, n = 4 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r33_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule39_counterexample_real : ¬ rule39.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule39.conditions rule39.body rule39.result rule39.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (-3 : ℝ) else if s = "n" then (4 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule39, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule39, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule39.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then (-3 : ℝ) else if s = "n" then (4 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule39, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule39, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule39, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at A = -1, a = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r38_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule44_counterexample_real : ¬ rule44.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule44.conditions rule44.body rule44.result rule44.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "A" then (-1 : ℝ) else if s = "a" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule44, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule44, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule44.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then (-1 : ℝ) else if s = "a" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule44, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule44, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule44, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at a = 1, n = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r43_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule49_counterexample_real : ¬ rule49.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule49.conditions rule49.body rule49.result rule49.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℝ) else if s = "n" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule49, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule49, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule49.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (1 : ℝ) else if s = "n" then (-3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule49, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule49, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule49, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at A = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r24_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule30_counterexample_real : ¬ rule30.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule30.conditions rule30.body rule30.result
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivHoldsUnder (fun s => if s = "A" then (-2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule30, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule30, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num)) ?_
  · simp [rule30, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule30, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

/-- counterexample: at A = 4, a = -3, c = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r29_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule35_counterexample_real : ¬ rule35.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule35.conditions rule35.body rule35.result rule35.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "A" then (4 : ℝ) else if s = "a" then (-3 : ℝ) else if s = "c" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule35, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule35, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule35.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then (4 : ℝ) else if s = "a" then (-3 : ℝ) else if s = "c" then (3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule35, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule35, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule35, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at B = -2, a = 1/2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r34_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule40_counterexample_real : ¬ rule40.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule40.conditions rule40.body rule40.result rule40.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "B" then (-2 : ℝ) else if s = "a" then ((1 : ℝ) / 2) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule40, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule40, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule40.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "B" then (-2 : ℝ) else if s = "a" then ((1 : ℝ) / 2) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule40, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule40, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule40, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at A = 1, a = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r39_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule45_counterexample_real : ¬ rule45.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule45.conditions rule45.body rule45.result rule45.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "A" then (1 : ℝ) else if s = "a" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule45, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule45, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule45.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then (1 : ℝ) else if s = "a" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule45, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule45, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule45, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1/2, d = 1/2, n = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi416r41_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule47_counterexample_real : ¬ rule47.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule47.conditions rule47.body rule47.result rule47.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "c" then ((1 : ℝ) / 2) else if s = "d" then ((1 : ℝ) / 2) else if s = "n" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule47, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule47, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num))
    (fun h w => w * (((rule47.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" then ((1 : ℝ) / 2) else if s = "d" then ((1 : ℝ) / 2) else if s = "n" then (-3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule47, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule47, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule47, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule33_nondegenerate_real : rule33_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule33_nondegenerate.conditions rule33_nondegenerate.body
    rule33_nondegenerate.result rule33_nondegenerate.integrals
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule33_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hn2 : (((env "b" * env "B") + (env "c" * env "C")) * env "n") +
      ((env "a" * env "A") * (env "n" + 1)) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule33_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule33_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule33_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule33_nondegenerate, Defined, eval, recEnv, Interp.real, hkm,
        Toolkit.intValue_real_neg_one] at h hn2 hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule33_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule33_nondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "b") * env "C")) +
            ((((-1) * env "a") * env "C") * Real.cos ((env "d" + (env "e" * w))))) +
            ((env "a" * env "B") * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) +
            (((((env "b" * env "B") + (env "c" * env "C")) * env "n") +
            ((env "a" * env "A") * (env "n" + 1))) * ((env "a" * (env "n" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule33_nondegenerate, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule33_nondegenerate.body =
        ((env "A" + (env "B" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "C" * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule33_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((env "B" * env "c") +
        (((-1) * env "b") * env "C")))).add ((hasDerivAt_const t ((((-1) * env "a") *
        env "C"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t ((env "a" * env "B"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2c : (((env "b" * env "B") + (env "c" * env "C")) * ((m : ℤ) : ℝ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℝ) + 1)) ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hn2
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*P*((m : ℤ) : ℝ) -
          env "C"*env "a"*env "c"*env "e"*P*((m : ℤ) : ℝ)) * hP +
          (-C*env "B"*env "e"*P*((m : ℤ) : ℝ) - env "C"*env "e"*P*S*((m : ℤ) : ℝ)) * hr1

theorem rule33_nondegenerate_complex : rule33_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule33_nondegenerate.conditions rule33_nondegenerate.body
    rule33_nondegenerate.result rule33_nondegenerate.integrals
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule33_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hn2 : (((env "b" * env "B") + (env "c" * env "C")) * env "n") +
      ((env "a" * env "A") * (env "n" + 1)) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule33_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule33_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule33_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule33_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule33_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn2 hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule33_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule33_nondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "b") * env "C")) +
            ((((-1) * env "a") * env "C") * Complex.cos ((env "d" + (env "e" * w))))) +
            ((env "a" * env "B") * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) +
            (((((env "b" * env "B") + (env "c" * env "C")) * env "n") +
            ((env "a" * env "A") * (env "n" + 1))) * ((env "a" * (env "n" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule33_nondegenerate, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule33_nondegenerate.body =
        ((env "A" + (env "B" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "C" * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule33_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((env "B" * env "c") +
        (((-1) * env "b") * env "C")))).add ((hasDerivAt_const t ((((-1) * env "a") *
        env "C"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t ((env "a" * env "B"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2c : (((env "b" * env "B") + (env "c" * env "C")) * ((m : ℤ) : ℂ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℂ) + 1)) ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hn2
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*P*((m : ℤ) : ℂ) -
          env "C"*env "a"*env "c"*env "e"*P*((m : ℤ) : ℂ)) * hP +
          (-C*env "B"*env "e"*P*((m : ℤ) : ℂ) - env "C"*env "e"*P*S*((m : ℤ) : ℂ)) * hr1

theorem rule34_nondegenerate_real : rule34_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule34_nondegenerate.conditions rule34_nondegenerate.body
    rule34_nondegenerate.result rule34_nondegenerate.integrals
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule34_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hn2 : ((env "c" * env "C") * env "n") + ((env "a" * env "A") * (env "n" + 1)) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule34_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule34_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule34_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule34_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule34_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule34_nondegenerate, Defined, eval, recEnv, Interp.real, hkm,
        Toolkit.intValue_real_neg_one] at h hn2 hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule34_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule34_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule34_nondegenerate.result) =
            fun w => ((((-1) *
            ((env "b" * env "C") + ((env "a" * env "C") * Real.cos ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) +
            ((((env "c" * env "C") * env "n") + ((env "a" * env "A") * (env "n" + 1))) *
            ((env "a" * (env "n" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule34_nondegenerate, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule34_nondegenerate.body =
        (env "A" + (env "C" * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule34_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul ((hasDerivAt_const t ((env "b" *
        env "C"))).add ((hasDerivAt_const t ((env "a" *
        env "C"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2c : ((env "c" * env "C") * ((m : ℤ) : ℝ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℝ) + 1)) ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hn2
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "c"*env "e"*P*((m : ℤ) : ℝ)) * hP +
          (-env "C"*env "e"*P*S*((m : ℤ) : ℝ)) * hr1

theorem rule34_nondegenerate_complex : rule34_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule34_nondegenerate.conditions rule34_nondegenerate.body
    rule34_nondegenerate.result rule34_nondegenerate.integrals
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule34_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hn2 : ((env "c" * env "C") * env "n") + ((env "a" * env "A") * (env "n" + 1)) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule34_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule34_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule34_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule34_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule34_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule34_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn2 hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule34_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule34_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule34_nondegenerate.result) =
            fun w => ((((-1) *
            ((env "b" * env "C") +
            ((env "a" * env "C") * Complex.cos ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) +
            ((((env "c" * env "C") * env "n") + ((env "a" * env "A") * (env "n" + 1))) *
            ((env "a" * (env "n" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule34_nondegenerate, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule34_nondegenerate.body =
        (env "A" + (env "C" * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule34_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul ((hasDerivAt_const t ((env "b" *
        env "C"))).add ((hasDerivAt_const t ((env "a" *
        env "C"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2c : ((env "c" * env "C") * ((m : ℤ) : ℂ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℂ) + 1)) ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hn2
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "c"*env "e"*P*((m : ℤ) : ℂ)) * hP +
          (-env "C"*env "e"*P*S*((m : ℤ) : ℂ)) * hr1

theorem rule35_nondegenerate_real : rule35_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule35_nondegenerate.conditions rule35_nondegenerate.body
    rule35_nondegenerate.result rule35_nondegenerate.integrals
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule35_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hn2 : ((env "b" * env "B") * env "n") + ((env "a" * env "A") * (env "n" + 1)) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule35_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule35_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule35_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule35_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule35_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule35_nondegenerate, Defined, eval, recEnv, Interp.real, hkm,
        Toolkit.intValue_real_neg_one] at h hn2 hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule35_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule35_nondegenerate.result) =
            fun w => ((((env "B" * env "c") +
            ((env "a" * env "B") * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) +
            ((((env "b" * env "B") * env "n") + ((env "a" * env "A") * (env "n" + 1))) *
            ((env "a" * (env "n" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule35_nondegenerate, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule35_nondegenerate.body =
        (env "A" + (env "B" * Real.cos ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule35_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "B" *
        env "c"))).add ((hasDerivAt_const t ((env "a" *
        env "B"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2c : ((env "b" * env "B") * ((m : ℤ) : ℝ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℝ) + 1)) ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hn2
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*P*((m : ℤ) : ℝ)) * hP +
          (-C*env "B"*env "e"*P*((m : ℤ) : ℝ)) * hr1

theorem rule35_nondegenerate_complex : rule35_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule35_nondegenerate.conditions rule35_nondegenerate.body
    rule35_nondegenerate.result rule35_nondegenerate.integrals
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule35_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hn2 : ((env "b" * env "B") * env "n") + ((env "a" * env "A") * (env "n" + 1)) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule35_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule35_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule35_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule35_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule35_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule35_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn2 hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule35_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule35_nondegenerate.result) =
            fun w => ((((env "B" * env "c") +
            ((env "a" * env "B") * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) +
            ((((env "b" * env "B") * env "n") + ((env "a" * env "A") * (env "n" + 1))) *
            ((env "a" * (env "n" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule35_nondegenerate, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule35_nondegenerate.body =
        (env "A" + (env "B" * Complex.cos ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule35_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "B" *
        env "c"))).add ((hasDerivAt_const t ((env "a" *
        env "B"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2c : ((env "b" * env "B") * ((m : ℤ) : ℂ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℂ) + 1)) ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hn2
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*P*((m : ℤ) : ℂ)) * hP +
          (-C*env "B"*env "e"*P*((m : ℤ) : ℂ)) * hr1

theorem rule47_nondegenerate_real : rule47_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule47_nondegenerate.conditions rule47_nondegenerate.body
    rule47_nondegenerate.result rule47_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule47_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule47_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rule47_nondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule47_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule47_nondegenerate])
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
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule47_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule47_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule47_nondegenerate, Defined, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) *
        ((((env "n" + 1) *
        (((env "a" * env "A") + (((-1) * env "b") * env "B")) + (((-1) * env "c") * env "C"))) +
        (((env "n" + 2) * ((env "a" * env "B") + (((-1) * env "b") * env "A"))) *
        Real.cos ((env "d" + (env "e" * t))))) +
        (((env "n" + 2) * ((env "a" * env "C") + (((-1) * env "c") * env "A"))) *
        Real.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule47_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule47_nondegenerate.result) =
            fun w => ((((-1) *
            ((((env "c" * env "B") + (((-1) * env "b") * env "C")) +
            (((-1) * ((env "a" * env "C") + (((-1) * env "c") * env "A"))) *
            Real.cos ((env "d" + (env "e" * w))))) +
            (((env "a" * env "B") + (((-1) * env "b") * env "A")) *
            Real.sin ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rule47_nondegenerate, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule47_nondegenerate.body =
        ((env "A" + (env "B" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "C" * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule47_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul (((hasDerivAt_const t (((env "c" * env "B") +
        (((-1) * env "b") * env "C")))).add ((hasDerivAt_const t (((-1) *
        ((env "a" * env "C") +
        (((-1) * env "c") *
        env "A"))))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (((env "a" * env "B") + (((-1) * env "b") * env "A")))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "b"^2 - env "A"*env "c"^2 + env "B"*env "a"*env "b" +
          env "C"*env "a"*env "c") * hP
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "A"*env "b"^3*env "e"*P*((m : ℤ) : ℝ) -
          C*env "A"*env "b"^3*env "e"*P - C*env "A"*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) -
          C*env "A"*env "b"*env "c"^2*env "e"*P +
          C*env "B"*env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℝ) +
          C*env "B"*env "a"*env "b"^2*env "e"*P +
          C*env "C"*env "a"*env "b"*env "c"*env "e"*P*((m : ℤ) : ℝ) +
          C*env "C"*env "a"*env "b"*env "c"*env "e"*P -
          env "A"*env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℝ) - env "A"*env "a"*env "b"^2*env "e"*P -
          env "A"*env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) - env "A"*env "a"*env "c"^2*env "e"*P -
          env "A"*env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℝ) -
          env "A"*env "b"^2*env "c"*env "e"*P*S - env "A"*env "c"^3*env "e"*P*S*((m : ℤ) : ℝ) -
          env "A"*env "c"^3*env "e"*P*S + env "B"*env "a"^2*env "b"*env "e"*P*((m : ℤ) : ℝ) +
          env "B"*env "a"^2*env "b"*env "e"*P +
          env "B"*env "a"*env "b"*env "c"*env "e"*P*S*((m : ℤ) : ℝ) +
          env "B"*env "a"*env "b"*env "c"*env "e"*P*S +
          env "C"*env "a"^2*env "c"*env "e"*P*((m : ℤ) : ℝ) + env "C"*env "a"^2*env "c"*env "e"*P +
          env "C"*env "a"*env "c"^2*env "e"*P*S*((m : ℤ) : ℝ) +
          env "C"*env "a"*env "c"^2*env "e"*P*S) * hP

theorem rule47_nondegenerate_complex : rule47_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule47_nondegenerate.conditions rule47_nondegenerate.body
    rule47_nondegenerate.result rule47_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule47_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule47_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rule47_nondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule47_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule47_nondegenerate])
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
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule47_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule47_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule47_nondegenerate, Defined, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) *
        ((((env "n" + 1) *
        (((env "a" * env "A") + (((-1) * env "b") * env "B")) + (((-1) * env "c") * env "C"))) +
        (((env "n" + 2) * ((env "a" * env "B") + (((-1) * env "b") * env "A"))) *
        Complex.cos ((env "d" + (env "e" * t))))) +
        (((env "n" + 2) * ((env "a" * env "C") + (((-1) * env "c") * env "A"))) *
        Complex.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule47_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule47_nondegenerate.result) =
            fun w => ((((-1) *
            ((((env "c" * env "B") + (((-1) * env "b") * env "C")) +
            (((-1) * ((env "a" * env "C") + (((-1) * env "c") * env "A"))) *
            Complex.cos ((env "d" + (env "e" * w))))) +
            (((env "a" * env "B") + (((-1) * env "b") * env "A")) *
            Complex.sin ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rule47_nondegenerate, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule47_nondegenerate.body =
        ((env "A" + (env "B" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "C" * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule47_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul (((hasDerivAt_const t (((env "c" * env "B") +
        (((-1) * env "b") * env "C")))).add ((hasDerivAt_const t (((-1) *
        ((env "a" * env "C") +
        (((-1) * env "c") *
        env "A"))))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (((env "a" * env "B") + (((-1) * env "b") * env "A")))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "b"^2 - env "A"*env "c"^2 + env "B"*env "a"*env "b" +
          env "C"*env "a"*env "c") * hP
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "A"*env "b"^3*env "e"*P*((m : ℤ) : ℂ) -
          C*env "A"*env "b"^3*env "e"*P - C*env "A"*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) -
          C*env "A"*env "b"*env "c"^2*env "e"*P +
          C*env "B"*env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℂ) +
          C*env "B"*env "a"*env "b"^2*env "e"*P +
          C*env "C"*env "a"*env "b"*env "c"*env "e"*P*((m : ℤ) : ℂ) +
          C*env "C"*env "a"*env "b"*env "c"*env "e"*P -
          env "A"*env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℂ) - env "A"*env "a"*env "b"^2*env "e"*P -
          env "A"*env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) - env "A"*env "a"*env "c"^2*env "e"*P -
          env "A"*env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℂ) -
          env "A"*env "b"^2*env "c"*env "e"*P*S - env "A"*env "c"^3*env "e"*P*S*((m : ℤ) : ℂ) -
          env "A"*env "c"^3*env "e"*P*S + env "B"*env "a"^2*env "b"*env "e"*P*((m : ℤ) : ℂ) +
          env "B"*env "a"^2*env "b"*env "e"*P +
          env "B"*env "a"*env "b"*env "c"*env "e"*P*S*((m : ℤ) : ℂ) +
          env "B"*env "a"*env "b"*env "c"*env "e"*P*S +
          env "C"*env "a"^2*env "c"*env "e"*P*((m : ℤ) : ℂ) + env "C"*env "a"^2*env "c"*env "e"*P +
          env "C"*env "a"*env "c"^2*env "e"*P*S*((m : ℤ) : ℂ) +
          env "C"*env "a"*env "c"^2*env "e"*P*S) * hP

theorem rule48_nondegenerate_real : rule48_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule48_nondegenerate.conditions rule48_nondegenerate.body
    rule48_nondegenerate.result rule48_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule48_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule48_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rule48_nondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule48_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule48_nondegenerate])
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
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule48_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule48_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule48_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule48_nondegenerate, Defined, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rule48_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) *
        ((((env "n" + 1) * ((env "a" * env "A") + (((-1) * env "c") * env "C"))) +
        (((((-1) * (env "n" + 2)) * env "b") * env "A") * Real.cos ((env "d" + (env "e" * t))))) +
        (((env "n" + 2) * ((env "a" * env "C") + (((-1) * env "c") * env "A"))) *
        Real.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule48_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule48_nondegenerate.result) =
            fun w => (((((env "b" * env "C") +
            (((env "a" * env "C") + (((-1) * env "c") * env "A")) *
            Real.cos ((env "d" + (env "e" * w))))) +
            ((env "b" * env "A") * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rule48_nondegenerate, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule48_nondegenerate.body =
        (env "A" + (env "C" * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule48_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((env "b" *
        env "C"))).add ((hasDerivAt_const t (((env "a" * env "C") +
        (((-1) * env "c") *
        env "A")))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t ((env "b" * env "A"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "b"^2 - env "A"*env "c"^2 + env "C"*env "a"*env "c") * hP
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "A"*env "b"^3*env "e"*P*((m : ℤ) : ℝ) -
          C*env "A"*env "b"^3*env "e"*P - C*env "A"*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) -
          C*env "A"*env "b"*env "c"^2*env "e"*P +
          C*env "C"*env "a"*env "b"*env "c"*env "e"*P*((m : ℤ) : ℝ) +
          C*env "C"*env "a"*env "b"*env "c"*env "e"*P -
          env "A"*env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℝ) - env "A"*env "a"*env "b"^2*env "e"*P -
          env "A"*env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) - env "A"*env "a"*env "c"^2*env "e"*P -
          env "A"*env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℝ) -
          env "A"*env "b"^2*env "c"*env "e"*P*S - env "A"*env "c"^3*env "e"*P*S*((m : ℤ) : ℝ) -
          env "A"*env "c"^3*env "e"*P*S + env "C"*env "a"^2*env "c"*env "e"*P*((m : ℤ) : ℝ) +
          env "C"*env "a"^2*env "c"*env "e"*P +
          env "C"*env "a"*env "c"^2*env "e"*P*S*((m : ℤ) : ℝ) +
          env "C"*env "a"*env "c"^2*env "e"*P*S) * hP

theorem rule48_nondegenerate_complex : rule48_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule48_nondegenerate.conditions rule48_nondegenerate.body
    rule48_nondegenerate.result rule48_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule48_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule48_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rule48_nondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule48_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule48_nondegenerate])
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
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule48_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule48_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule48_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule48_nondegenerate, Defined, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rule48_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) *
        ((((env "n" + 1) * ((env "a" * env "A") + (((-1) * env "c") * env "C"))) +
        (((((-1) * (env "n" + 2)) * env "b") * env "A") *
        Complex.cos ((env "d" + (env "e" * t))))) +
        (((env "n" + 2) * ((env "a" * env "C") + (((-1) * env "c") * env "A"))) *
        Complex.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule48_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule48_nondegenerate.result) =
            fun w => (((((env "b" * env "C") +
            (((env "a" * env "C") + (((-1) * env "c") * env "A")) *
            Complex.cos ((env "d" + (env "e" * w))))) +
            ((env "b" * env "A") * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rule48_nondegenerate, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule48_nondegenerate.body =
        (env "A" + (env "C" * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule48_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((env "b" *
        env "C"))).add ((hasDerivAt_const t (((env "a" * env "C") +
        (((-1) * env "c") *
        env "A")))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t ((env "b" * env "A"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "b"^2 - env "A"*env "c"^2 + env "C"*env "a"*env "c") * hP
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "A"*env "b"^3*env "e"*P*((m : ℤ) : ℂ) -
          C*env "A"*env "b"^3*env "e"*P - C*env "A"*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) -
          C*env "A"*env "b"*env "c"^2*env "e"*P +
          C*env "C"*env "a"*env "b"*env "c"*env "e"*P*((m : ℤ) : ℂ) +
          C*env "C"*env "a"*env "b"*env "c"*env "e"*P -
          env "A"*env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℂ) - env "A"*env "a"*env "b"^2*env "e"*P -
          env "A"*env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) - env "A"*env "a"*env "c"^2*env "e"*P -
          env "A"*env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℂ) -
          env "A"*env "b"^2*env "c"*env "e"*P*S - env "A"*env "c"^3*env "e"*P*S*((m : ℤ) : ℂ) -
          env "A"*env "c"^3*env "e"*P*S + env "C"*env "a"^2*env "c"*env "e"*P*((m : ℤ) : ℂ) +
          env "C"*env "a"^2*env "c"*env "e"*P +
          env "C"*env "a"*env "c"^2*env "e"*P*S*((m : ℤ) : ℂ) +
          env "C"*env "a"*env "c"^2*env "e"*P*S) * hP

theorem rule49_nondegenerate_real : rule49_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule49_nondegenerate.conditions rule49_nondegenerate.body
    rule49_nondegenerate.result rule49_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule49_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule49_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rule49_nondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule49_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule49_nondegenerate])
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
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule49_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule49_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule49_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule49_nondegenerate, Defined, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rule49_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) *
        ((((env "n" + 1) * ((env "a" * env "A") + (((-1) * env "b") * env "B"))) +
        (((env "n" + 2) * ((env "a" * env "B") + (((-1) * env "b") * env "A"))) *
        Real.cos ((env "d" + (env "e" * t))))) +
        (((((-1) * (env "n" + 2)) * env "c") * env "A") *
        Real.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule49_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule49_nondegenerate.result) =
            fun w => ((((-1) *
            (((env "c" * env "B") + ((env "c" * env "A") * Real.cos ((env "d" + (env "e" * w))))) +
            (((env "a" * env "B") + (((-1) * env "b") * env "A")) *
            Real.sin ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rule49_nondegenerate, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule49_nondegenerate.body =
        (env "A" + (env "B" * Real.cos ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule49_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul (((hasDerivAt_const t ((env "c" *
        env "B"))).add ((hasDerivAt_const t ((env "c" *
        env "A"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (((env "a" * env "B") + (((-1) * env "b") * env "A")))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "b"^2 - env "A"*env "c"^2 + env "B"*env "a"*env "b") * hP
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "A"*env "b"^3*env "e"*P*((m : ℤ) : ℝ) -
          C*env "A"*env "b"^3*env "e"*P - C*env "A"*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) -
          C*env "A"*env "b"*env "c"^2*env "e"*P +
          C*env "B"*env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℝ) +
          C*env "B"*env "a"*env "b"^2*env "e"*P -
          env "A"*env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℝ) - env "A"*env "a"*env "b"^2*env "e"*P -
          env "A"*env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) - env "A"*env "a"*env "c"^2*env "e"*P -
          env "A"*env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℝ) -
          env "A"*env "b"^2*env "c"*env "e"*P*S - env "A"*env "c"^3*env "e"*P*S*((m : ℤ) : ℝ) -
          env "A"*env "c"^3*env "e"*P*S + env "B"*env "a"^2*env "b"*env "e"*P*((m : ℤ) : ℝ) +
          env "B"*env "a"^2*env "b"*env "e"*P +
          env "B"*env "a"*env "b"*env "c"*env "e"*P*S*((m : ℤ) : ℝ) +
          env "B"*env "a"*env "b"*env "c"*env "e"*P*S) * hP

theorem rule49_nondegenerate_complex : rule49_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule49_nondegenerate.conditions rule49_nondegenerate.body
    rule49_nondegenerate.result rule49_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule49_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule49_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rule49_nondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule49_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule49_nondegenerate])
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
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule49_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule49_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule49_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule49_nondegenerate, Defined, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rule49_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) *
        ((((env "n" + 1) * ((env "a" * env "A") + (((-1) * env "b") * env "B"))) +
        (((env "n" + 2) * ((env "a" * env "B") + (((-1) * env "b") * env "A"))) *
        Complex.cos ((env "d" + (env "e" * t))))) +
        (((((-1) * (env "n" + 2)) * env "c") * env "A") *
        Complex.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule49_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule49_nondegenerate.result) =
            fun w => ((((-1) *
            (((env "c" * env "B") +
            ((env "c" * env "A") * Complex.cos ((env "d" + (env "e" * w))))) +
            (((env "a" * env "B") + (((-1) * env "b") * env "A")) *
            Complex.sin ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rule49_nondegenerate, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule49_nondegenerate.body =
        (env "A" + (env "B" * Complex.cos ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule49_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul (((hasDerivAt_const t ((env "c" *
        env "B"))).add ((hasDerivAt_const t ((env "c" *
        env "A"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (((env "a" * env "B") + (((-1) * env "b") * env "A")))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "b"^2 - env "A"*env "c"^2 + env "B"*env "a"*env "b") * hP
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "A"*env "b"^3*env "e"*P*((m : ℤ) : ℂ) -
          C*env "A"*env "b"^3*env "e"*P - C*env "A"*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) -
          C*env "A"*env "b"*env "c"^2*env "e"*P +
          C*env "B"*env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℂ) +
          C*env "B"*env "a"*env "b"^2*env "e"*P -
          env "A"*env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℂ) - env "A"*env "a"*env "b"^2*env "e"*P -
          env "A"*env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) - env "A"*env "a"*env "c"^2*env "e"*P -
          env "A"*env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℂ) -
          env "A"*env "b"^2*env "c"*env "e"*P*S - env "A"*env "c"^3*env "e"*P*S*((m : ℤ) : ℂ) -
          env "A"*env "c"^3*env "e"*P*S + env "B"*env "a"^2*env "b"*env "e"*P*((m : ℤ) : ℂ) +
          env "B"*env "a"^2*env "b"*env "e"*P +
          env "B"*env "a"*env "b"*env "c"*env "e"*P*S*((m : ℤ) : ℂ) +
          env "B"*env "a"*env "b"*env "c"*env "e"*P*S) * hP

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule36_nondegenerate_real : rule36_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule36_nondegenerate.conditions rule36_nondegenerate.body
    rule36_nondegenerate.result
  intro env hc t hF
  have hn1 : (env "b") ^ 2 + (env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule36_nondegenerate])
  have hr2 : (env "b" * env "B") + (env "c" * env "C") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.int 0)) (by simp [rule36_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule36_nondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule36_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule36_nondegenerate.body →
      (m < 0 → ((env "b" * Real.cos ((env "d" + (env "e" * w)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule36_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule36_nondegenerate, Defined, eval, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h hn1 hn3_0 hn3_1 ⊢
    tauto
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w)
        rule36_nondegenerate.result) =
            fun w => ((((env "c" * env "B") + (((-1) * env "b") * env "C")) *
            (((env "b" * Real.cos ((env "d" + (env "e" * w)))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) * ((env "b") ^ 2 + (env "c") ^ 2)))⁻¹) := by
      funext w
      simp [rule36_nondegenerate, eval, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule36_nondegenerate.body =
        ((env "B" * Real.cos ((env "d" + (env "e" * t)))) +
        (env "C" * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule36_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((hasDerivAt_const t (((env "c" * env "B") +
        (((-1) * env "b") * env "C")))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) (((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * ((env "b") ^ 2 + (env "c") ^ 2)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (0) * hP + (-C*env "b" - env "c"*S) * hr2
    · have hdm : ((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "b"^3*env "e"*P*((m : ℤ) : ℝ) -
          env "B"*env "b"^3*env "e"*P - env "C"*env "b"^2*env "c"*env "e"*P*((m : ℤ) : ℝ) -
          env "C"*env "b"^2*env "c"*env "e"*P) * hP +
          (-2*C*env "b"*env "c"*env "e"*P*S*((m : ℤ) : ℝ) - 2*C*env "b"*env "c"*env "e"*P*S +
          env "b"^2*env "e"*P*S^2*((m : ℤ) : ℝ) + env "b"^2*env "e"*P*S^2 -
          env "b"^2*env "e"*P*((m : ℤ) : ℝ) - env "b"^2*env "e"*P -
          env "c"^2*env "e"*P*S^2*((m : ℤ) : ℝ) - env "c"^2*env "e"*P*S^2) * hr2

theorem rule36_nondegenerate_complex : rule36_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule36_nondegenerate.conditions rule36_nondegenerate.body
    rule36_nondegenerate.result
  intro env hc t hF
  have hn1 : (env "b") ^ 2 + (env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule36_nondegenerate])
  have hr2 : (env "b" * env "B") + (env "c" * env "C") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.int 0)) (by simp [rule36_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule36_nondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule36_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule36_nondegenerate.body →
      (m < 0 → ((env "b" * Complex.cos ((env "d" + (env "e" * w)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule36_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule36_nondegenerate, Defined, eval, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h hn1 hn3_0 hn3_1 ⊢
    tauto
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule36_nondegenerate.result) =
            fun w => ((((env "c" * env "B") + (((-1) * env "b") * env "C")) *
            (((env "b" * Complex.cos ((env "d" + (env "e" * w)))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) * ((env "b") ^ 2 + (env "c") ^ 2)))⁻¹) := by
      funext w
      simp [rule36_nondegenerate, eval, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule36_nondegenerate.body =
        ((env "B" * Complex.cos ((env "d" + (env "e" * t)))) +
        (env "C" * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule36_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((hasDerivAt_const t (((env "c" * env "B") +
        (((-1) * env "b") * env "C")))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) (((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * ((env "b") ^ 2 + (env "c") ^ 2)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (0) * hP + (-C*env "b" - env "c"*S) * hr2
    · have hdm : ((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "b"^3*env "e"*P*((m : ℤ) : ℂ) -
          env "B"*env "b"^3*env "e"*P - env "C"*env "b"^2*env "c"*env "e"*P*((m : ℤ) : ℂ) -
          env "C"*env "b"^2*env "c"*env "e"*P) * hP +
          (-2*C*env "b"*env "c"*env "e"*P*S*((m : ℤ) : ℂ) - 2*C*env "b"*env "c"*env "e"*P*S +
          env "b"^2*env "e"*P*S^2*((m : ℤ) : ℂ) + env "b"^2*env "e"*P*S^2 -
          env "b"^2*env "e"*P*((m : ℤ) : ℂ) - env "b"^2*env "e"*P -
          env "c"^2*env "e"*P*S^2*((m : ℤ) : ℂ) - env "c"^2*env "e"*P*S^2) * hr2

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule30_nondegenerate_real : rule30_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule30_nondegenerate.conditions rule30_nondegenerate.body
    rule30_nondegenerate.result
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule30_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr2 : (((env "b" * env "B") + (env "c" * env "C")) * env "n") +
      ((env "a" * env "A") * (env "n" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule30_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule30_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule30_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule30_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule30_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w)
        rule30_nondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "b") * env "C")) +
            ((((-1) * env "a") * env "C") * Real.cos ((env "d" + (env "e" * w))))) +
            ((env "a" * env "B") * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) := by
      funext w
      simp [rule30_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule30_nondegenerate.body =
        ((env "A" + (env "B" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "C" * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule30_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((env "B" * env "c") +
        (((-1) * env "b") * env "C")))).add ((hasDerivAt_const t ((((-1) * env "a") *
        env "C"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t ((env "a" * env "B"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : (((env "b" * env "B") + (env "c" * env "C")) * ((m : ℤ) : ℝ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℝ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hr2
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hn3_0 ?_
      linear_combination (0) * hP + (0) * hr1 + (-1) * hr2c
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*P*((m : ℤ) : ℝ) -
          env "C"*env "a"*env "c"*env "e"*P*((m : ℤ) : ℝ)) * hP +
          (-C*env "B"*env "e"*P*((m : ℤ) : ℝ) - env "C"*env "e"*P*S*((m : ℤ) : ℝ)) * hr1 +
          (-C*env "b"*env "e"*P - env "a"*env "e"*P - env "c"*env "e"*P*S) * hr2c

theorem rule30_nondegenerate_complex : rule30_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule30_nondegenerate.conditions rule30_nondegenerate.body
    rule30_nondegenerate.result
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule30_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hr2 : (((env "b" * env "B") + (env "c" * env "C")) * env "n") +
      ((env "a" * env "A") * (env "n" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule30_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule30_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule30_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule30_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule30_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule30_nondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "b") * env "C")) +
            ((((-1) * env "a") * env "C") * Complex.cos ((env "d" + (env "e" * w))))) +
            ((env "a" * env "B") * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) := by
      funext w
      simp [rule30_nondegenerate, eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule30_nondegenerate.body =
        ((env "A" + (env "B" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "C" * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule30_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((env "B" * env "c") +
        (((-1) * env "b") * env "C")))).add ((hasDerivAt_const t ((((-1) * env "a") *
        env "C"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t ((env "a" * env "B"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : (((env "b" * env "B") + (env "c" * env "C")) * ((m : ℤ) : ℂ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℂ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hr2
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hn3_0 ?_
      linear_combination (0) * hP + (0) * hr1 + (-1) * hr2c
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*P*((m : ℤ) : ℂ) -
          env "C"*env "a"*env "c"*env "e"*P*((m : ℤ) : ℂ)) * hP +
          (-C*env "B"*env "e"*P*((m : ℤ) : ℂ) - env "C"*env "e"*P*S*((m : ℤ) : ℂ)) * hr1 +
          (-C*env "b"*env "e"*P - env "a"*env "e"*P - env "c"*env "e"*P*S) * hr2c

theorem rule31_nondegenerate_real : rule31_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule31_nondegenerate.conditions rule31_nondegenerate.body
    rule31_nondegenerate.result
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule31_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr2 : ((env "c" * env "C") * env "n") + ((env "a" * env "A") * (env "n" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule31_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule31_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule31_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule31_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule31_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule31_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w)
        rule31_nondegenerate.result) =
            fun w => ((((-1) *
            ((env "b" * env "C") + ((env "a" * env "C") * Real.cos ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) := by
      funext w
      simp [rule31_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule31_nondegenerate.body =
        (env "A" + (env "C" * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule31_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((-1))).mul ((hasDerivAt_const t ((env "b" *
        env "C"))).add ((hasDerivAt_const t ((env "a" *
        env "C"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : ((env "c" * env "C") * ((m : ℤ) : ℝ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℝ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hr2
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hn3_0 ?_
      linear_combination (0) * hP + (0) * hr1 + (-1) * hr2c
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "c"*env "e"*P*((m : ℤ) : ℝ)) * hP +
          (-env "C"*env "e"*P*S*((m : ℤ) : ℝ)) * hr1 +
          (-C*env "b"*env "e"*P - env "a"*env "e"*P - env "c"*env "e"*P*S) * hr2c

theorem rule31_nondegenerate_complex : rule31_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule31_nondegenerate.conditions rule31_nondegenerate.body
    rule31_nondegenerate.result
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule31_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hr2 : ((env "c" * env "C") * env "n") + ((env "a" * env "A") * (env "n" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule31_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule31_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule31_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule31_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule31_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule31_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule31_nondegenerate.result) =
            fun w => ((((-1) *
            ((env "b" * env "C") +
            ((env "a" * env "C") * Complex.cos ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) := by
      funext w
      simp [rule31_nondegenerate, eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule31_nondegenerate.body =
        (env "A" + (env "C" * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule31_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((-1))).mul ((hasDerivAt_const t ((env "b" *
        env "C"))).add ((hasDerivAt_const t ((env "a" *
        env "C"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : ((env "c" * env "C") * ((m : ℤ) : ℂ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℂ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hr2
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hn3_0 ?_
      linear_combination (0) * hP + (0) * hr1 + (-1) * hr2c
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "c"*env "e"*P*((m : ℤ) : ℂ)) * hP +
          (-env "C"*env "e"*P*S*((m : ℤ) : ℂ)) * hr1 +
          (-C*env "b"*env "e"*P - env "a"*env "e"*P - env "c"*env "e"*P*S) * hr2c

theorem rule32_nondegenerate_real : rule32_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule32_nondegenerate.conditions rule32_nondegenerate.body
    rule32_nondegenerate.result
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule32_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr2 : ((env "b" * env "B") * env "n") + ((env "a" * env "A") * (env "n" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule32_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule32_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule32_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w)
        rule32_nondegenerate.result) =
            fun w => ((((env "B" * env "c") +
            ((env "a" * env "B") * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) := by
      funext w
      simp [rule32_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule32_nondegenerate.body =
        (env "A" + (env "B" * Real.cos ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule32_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((env "B" *
        env "c"))).add ((hasDerivAt_const t ((env "a" *
        env "B"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : ((env "b" * env "B") * ((m : ℤ) : ℝ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℝ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hr2
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hn3_0 ?_
      linear_combination (0) * hP + (0) * hr1 + (-1) * hr2c
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*P*((m : ℤ) : ℝ)) * hP +
          (-C*env "B"*env "e"*P*((m : ℤ) : ℝ)) * hr1 +
          (-C*env "b"*env "e"*P - env "a"*env "e"*P - env "c"*env "e"*P*S) * hr2c

theorem rule32_nondegenerate_complex : rule32_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule32_nondegenerate.conditions rule32_nondegenerate.body
    rule32_nondegenerate.result
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule32_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hr2 : ((env "b" * env "B") * env "n") + ((env "a" * env "A") * (env "n" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rule32_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule32_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule32_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule32_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule32_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule32_nondegenerate.result) =
            fun w => ((((env "B" * env "c") +
            ((env "a" * env "B") * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) := by
      funext w
      simp [rule32_nondegenerate, eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule32_nondegenerate.body =
        (env "A" + (env "B" * Complex.cos ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule32_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((env "B" *
        env "c"))).add ((hasDerivAt_const t ((env "a" *
        env "B"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : ((env "b" * env "B") * ((m : ℤ) : ℂ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℂ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hr2
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hn3_0 ?_
      linear_combination (0) * hP + (0) * hr1 + (-1) * hr2c
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*P*((m : ℤ) : ℂ)) * hP +
          (-C*env "B"*env "e"*P*((m : ℤ) : ℂ)) * hr1 +
          (-C*env "b"*env "e"*P - env "a"*env "e"*P - env "c"*env "e"*P*S) * hr2c

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule37_nondegenerate_real : rule37_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule37_nondegenerate.conditions rule37_nondegenerate.body
    rule37_nondegenerate.result rule37_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule37_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule37_nondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule37_nondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule37_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hb0 : 0 < m := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule37_nondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule37_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule37_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule37_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, emmm1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule37_nondegenerate, Defined, eval, recEnv, Interp.real, hkm,
        Toolkit.intValue_real_neg_one] at h hn1 hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rule37_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
        (((((env "a" * ((env "b" * env "B") + (env "c" * env "C"))) * env "n") +
        (((env "a") ^ 2 * env "A") * (env "n" + 1))) +
        (((env "n" *
        ((((env "a") ^ 2 * env "B") + (((-1) * env "B") * (env "c") ^ 2)) +
        ((env "b" * env "c") * env "C"))) + (((env "a" * env "b") * env "A") * (env "n" + 1))) *
        Real.cos ((env "d" + (env "e" * t))))) +
        (((env "n" *
        ((((env "b" * env "B") * env "c") + ((env "a") ^ 2 * env "C")) +
        (((-1) * (env "b") ^ 2) * env "C"))) + (((env "a" * env "c") * env "A") * (env "n" + 1))) *
        Real.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, emmm1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule37_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule37_nondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "b") * env "C")) +
            ((((-1) * env "a") * env "C") * Real.cos ((env "d" + (env "e" * w))))) +
            ((env "a" * env "B") * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) + (1 * ((env "a" * (env "n" + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule37_nondegenerate, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule37_nondegenerate.body =
        ((env "A" + (env "B" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "C" * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule37_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((env "B" * env "c") +
        (((-1) * env "b") * env "C")))).add ((hasDerivAt_const t ((((-1) * env "a") *
        env "C"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t ((env "a" * env "B"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = Pm
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*Pm*((m : ℤ) : ℝ) -
          env "C"*env "a"*env "c"*env "e"*Pm*((m : ℤ) : ℝ)) * hP

set_option maxHeartbeats 1000000 in
theorem rule37_nondegenerate_complex : rule37_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule37_nondegenerate.conditions rule37_nondegenerate.body
    rule37_nondegenerate.result rule37_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule37_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule37_nondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule37_nondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule37_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hb0 : 0 < m := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule37_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule37_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule37_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule37_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, emmm1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule37_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn1 hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rule37_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
        (((((env "a" * ((env "b" * env "B") + (env "c" * env "C"))) * env "n") +
        (((env "a") ^ 2 * env "A") * (env "n" + 1))) +
        (((env "n" *
        ((((env "a") ^ 2 * env "B") + (((-1) * env "B") * (env "c") ^ 2)) +
        ((env "b" * env "c") * env "C"))) + (((env "a" * env "b") * env "A") * (env "n" + 1))) *
        Complex.cos ((env "d" + (env "e" * t))))) +
        (((env "n" *
        ((((env "b" * env "B") * env "c") + ((env "a") ^ 2 * env "C")) +
        (((-1) * (env "b") ^ 2) * env "C"))) + (((env "a" * env "c") * env "A") * (env "n" + 1))) *
        Complex.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, emmm1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule37_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule37_nondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "b") * env "C")) +
            ((((-1) * env "a") * env "C") * Complex.cos ((env "d" + (env "e" * w))))) +
            ((env "a" * env "B") * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) + (1 * ((env "a" * (env "n" + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule37_nondegenerate, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule37_nondegenerate.body =
        ((env "A" + (env "B" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "C" * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule37_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((env "B" * env "c") +
        (((-1) * env "b") * env "C")))).add ((hasDerivAt_const t ((((-1) * env "a") *
        env "C"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t ((env "a" * env "B"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = Pm
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*Pm*((m : ℤ) : ℂ) -
          env "C"*env "a"*env "c"*env "e"*Pm*((m : ℤ) : ℂ)) * hP

set_option maxHeartbeats 1000000 in
theorem rule38_nondegenerate_real : rule38_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule38_nondegenerate.conditions rule38_nondegenerate.body
    rule38_nondegenerate.result rule38_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule38_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule38_nondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule38_nondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule38_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hb0 : 0 < m := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule38_nondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule38_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule38_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule38_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, emmm1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule38_nondegenerate, Defined, eval, recEnv, Interp.real, hkm,
        Toolkit.intValue_real_neg_one] at h hn1 hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rule38_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
        ((((((env "a" * env "c") * env "C") * env "n") +
        (((env "a") ^ 2 * env "A") * (env "n" + 1))) +
        (((((env "c" * env "b") * env "C") * env "n") +
        (((env "a" * env "b") * env "A") * (env "n" + 1))) *
        Real.cos ((env "d" + (env "e" * t))))) +
        ((((((env "a") ^ 2 * env "C") * env "n") +
        ((((-1) * (env "b") ^ 2) * env "C") * env "n")) +
        (((env "a" * env "c") * env "A") * (env "n" + 1))) *
        Real.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, emmm1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule38_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule38_nondegenerate.result) =
            fun w => ((((-1) *
            ((env "b" * env "C") + ((env "a" * env "C") * Real.cos ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) + (1 * ((env "a" * (env "n" + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule38_nondegenerate, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule38_nondegenerate.body =
        (env "A" + (env "C" * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule38_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul ((hasDerivAt_const t ((env "b" *
        env "C"))).add ((hasDerivAt_const t ((env "a" *
        env "C"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = Pm
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "c"*env "e"*Pm*((m : ℤ) : ℝ)) * hP

set_option maxHeartbeats 1000000 in
theorem rule38_nondegenerate_complex : rule38_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule38_nondegenerate.conditions rule38_nondegenerate.body
    rule38_nondegenerate.result rule38_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule38_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule38_nondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule38_nondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule38_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hb0 : 0 < m := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule38_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule38_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule38_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule38_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, emmm1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule38_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn1 hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rule38_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
        ((((((env "a" * env "c") * env "C") * env "n") +
        (((env "a") ^ 2 * env "A") * (env "n" + 1))) +
        (((((env "c" * env "b") * env "C") * env "n") +
        (((env "a" * env "b") * env "A") * (env "n" + 1))) *
        Complex.cos ((env "d" + (env "e" * t))))) +
        ((((((env "a") ^ 2 * env "C") * env "n") +
        ((((-1) * (env "b") ^ 2) * env "C") * env "n")) +
        (((env "a" * env "c") * env "A") * (env "n" + 1))) *
        Complex.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, emmm1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule38_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule38_nondegenerate.result) =
            fun w => ((((-1) *
            ((env "b" * env "C") +
            ((env "a" * env "C") * Complex.cos ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) + (1 * ((env "a" * (env "n" + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule38_nondegenerate, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule38_nondegenerate.body =
        (env "A" + (env "C" * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule38_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul ((hasDerivAt_const t ((env "b" *
        env "C"))).add ((hasDerivAt_const t ((env "a" *
        env "C"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = Pm
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "c"*env "e"*Pm*((m : ℤ) : ℂ)) * hP

set_option maxHeartbeats 1000000 in
theorem rule39_nondegenerate_real : rule39_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule39_nondegenerate.conditions rule39_nondegenerate.body
    rule39_nondegenerate.result rule39_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule39_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule39_nondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule39_nondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hb0 : 0 < m := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule39_nondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule39_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule39_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, emmm1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule39_nondegenerate, Defined, eval, recEnv, Interp.real, hkm,
        Toolkit.intValue_real_neg_one] at h hn1 hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rule39_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
        ((((((env "a" * env "b") * env "B") * env "n") +
        (((env "a") ^ 2 * env "A") * (env "n" + 1))) +
        ((((((env "a") ^ 2 * env "B") * env "n") +
        ((((-1) * (env "c") ^ 2) * env "B") * env "n")) +
        (((env "a" * env "b") * env "A") * (env "n" + 1))) *
        Real.cos ((env "d" + (env "e" * t))))) +
        (((((env "b" * env "c") * env "B") * env "n") +
        (((env "a" * env "c") * env "A") * (env "n" + 1))) *
        Real.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, emmm1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule39_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule39_nondegenerate.result) =
            fun w => ((((env "B" * env "c") +
            ((env "a" * env "B") * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) + (1 * ((env "a" * (env "n" + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule39_nondegenerate, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule39_nondegenerate.body =
        (env "A" + (env "B" * Real.cos ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule39_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "B" *
        env "c"))).add ((hasDerivAt_const t ((env "a" *
        env "B"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = Pm
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*Pm*((m : ℤ) : ℝ)) * hP

set_option maxHeartbeats 1000000 in
theorem rule39_nondegenerate_complex : rule39_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule39_nondegenerate.conditions rule39_nondegenerate.body
    rule39_nondegenerate.result rule39_nondegenerate.integrals
  intro env hc t hF
  have hn1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule39_nondegenerate])
  have hn1v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule39_nondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule39_nondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule39_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hb0 : 0 < m := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule39_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule39_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule39_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule39_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, emmm1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule39_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn1 hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rule39_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
        ((((((env "a" * env "b") * env "B") * env "n") +
        (((env "a") ^ 2 * env "A") * (env "n" + 1))) +
        ((((((env "a") ^ 2 * env "B") * env "n") +
        ((((-1) * (env "c") ^ 2) * env "B") * env "n")) +
        (((env "a" * env "b") * env "A") * (env "n" + 1))) *
        Complex.cos ((env "d" + (env "e" * t))))) +
        (((((env "b" * env "c") * env "B") * env "n") +
        (((env "a" * env "c") * env "A") * (env "n" + 1))) *
        Complex.sin ((env "d" + (env "e" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, emmm1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule39_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule39_nondegenerate.result) =
            fun w => ((((env "B" * env "c") +
            ((env "a" * env "B") * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) + (1 * ((env "a" * (env "n" + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule39_nondegenerate, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule39_nondegenerate.body =
        (env "A" + (env "B" * Complex.cos ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule39_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "B" *
        env "c"))).add ((hasDerivAt_const t ((env "a" *
        env "B"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = Pm
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*Pm*((m : ℤ) : ℂ)) * hP

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rule40_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule40_nondegenerate_real : rule40_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule40_nondegenerate.conditions rule40_nondegenerate.body rule40_nondegenerate.result rule40_nondegenerate.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  refine antiderivRec_lin2 Calc.real _ ((rule40_nondegenerate.integrals[0]!).2) ((rule40_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rule40_nondegenerate, Defined, eval, hm1] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.int 0)) (by simp [rule40_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0)) (by simp [rule40_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc1
  have hc2 := hcs (.ne (.var "b") (.int 0)) (by simp [rule40_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [Defined, eval, hm1, hc2]
  · simp [Calc.real, rule40_nondegenerate, eval, Ok, Expr.varList, h2]
    assumption
  · simp [rule40_nondegenerate, Defined, eval]
    assumption
  · simp [Calc.real, droot, Real.sqrt_eq_zero', rule40_nondegenerate, eval, Ok, Expr.varList, hm1, h2]
    assumption
  · simp [droot, Real.sqrt_eq_zero', rule40_nondegenerate, Defined, eval, hm1]
    simp_all
  · simp [droot, rule40_nondegenerate, eval, hm1]
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.6 #27: rewriting as another integral. -/
theorem rubi416r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions
      rule33_nondegenerate.body rule33_nondegenerate.result
      rule33_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule33_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hb1 h1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : (b * B + c * C) * n + a * A * (n + 1) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real :=
  rubi416r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF .complex :=
  rubi416r27Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #28: rewriting as another integral. -/
theorem rubi416r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions
      rule34_nondegenerate.body rule34_nondegenerate.result
      rule34_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule34_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).add_const _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hb1 h1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : c * C * n + a * A * (n + 1) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real :=
  rubi416r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex :=
  rubi416r28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #29: rewriting as another integral. -/
theorem rubi416r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule35_nondegenerate.conditions
      rule35_nondegenerate.body rule35_nondegenerate.result
      rule35_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule35_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hb1 h1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : b * B * n + a * A * (n + 1) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule35_nondegenerate_fractional_real : rule35_nondegenerate.HoldsF .real :=
  rubi416r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule35_nondegenerate_fractional_complex : rule35_nondegenerate.HoldsF .complex :=
  rubi416r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #41: raising `n` by 1. -/
theorem rubi416r41Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule47_nondegenerate.conditions
      rule47_nondegenerate.body rule47_nondegenerate.result
      rule47_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule47_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).fun_add
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg).add_const _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd1.self_of_nhds
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule47_nondegenerate_fractional_real : rule47_nondegenerate.HoldsF .real :=
  rubi416r41Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule47_nondegenerate_fractional_complex : rule47_nondegenerate.HoldsF .complex :=
  rubi416r41Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.6 #42: raising `n` by 1. -/
theorem rubi416r42Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule48_nondegenerate.conditions
      rule48_nondegenerate.body rule48_nondegenerate.result
      rule48_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule48_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hd1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule48_nondegenerate_fractional_real : rule48_nondegenerate.HoldsF .real :=
  rubi416r42Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule48_nondegenerate_fractional_complex : rule48_nondegenerate.HoldsF .complex :=
  rubi416r42Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.6 #43: raising `n` by 1. -/
theorem rubi416r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule49_nondegenerate.conditions
      rule49_nondegenerate.body rule49_nondegenerate.result
      rule49_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule49_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).fun_add
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg).add_const _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd1.self_of_nhds
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule49_nondegenerate_fractional_real : rule49_nondegenerate.HoldsF .real :=
  rubi416r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule49_nondegenerate_fractional_complex : rule49_nondegenerate.HoldsF .complex :=
  rubi416r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.6 #30: closed form. -/
theorem rubi416r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule36_nondegenerate.conditions
      rule36_nondegenerate.body rule36_nondegenerate.result := by
  intro env hcs t hF
  simp [rule36_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "B" = B, env "C" = C, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, he1, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp' (f := fun v => b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hd1.self_of_nhds (((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  have hp1 : P.pow (b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 hp1
  generalize P.pow (b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : b * cs1 + c * sn1 = z1 at *
  generalize hw1 : b ^ 2 + c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real :=
  rubi416r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF .complex :=
  rubi416r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #24: closed form. -/
theorem rubi416r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body rule30_nondegenerate.result := by
  intro env hcs t hF
  simp [rule30_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, he2, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).congr_deriv ?_
  clear hb1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real :=
  rubi416r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF .complex :=
  rubi416r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #25: closed form. -/
theorem rubi416r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule31_nondegenerate.conditions
      rule31_nondegenerate.body rule31_nondegenerate.result := by
  intro env hcs t hF
  simp [rule31_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, he2, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).add_const _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).congr_deriv ?_
  clear hb1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule31_nondegenerate_fractional_real : rule31_nondegenerate.HoldsF .real :=
  rubi416r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule31_nondegenerate_fractional_complex : rule31_nondegenerate.HoldsF .complex :=
  rubi416r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #26: closed form. -/
theorem rubi416r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule32_nondegenerate.conditions
      rule32_nondegenerate.body rule32_nondegenerate.result := by
  intro env hcs t hF
  simp [rule32_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, he2, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).congr_deriv ?_
  clear hb1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real :=
  rubi416r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex :=
  rubi416r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #31: lowering `n` by 1. -/
theorem rubi416r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule37_nondegenerate.conditions
      rule37_nondegenerate.body rule37_nondegenerate.result
      rule37_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule37_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule37_nondegenerate_fractional_real : rule37_nondegenerate.HoldsF .real :=
  rubi416r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule37_nondegenerate_fractional_complex : rule37_nondegenerate.HoldsF .complex :=
  rubi416r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.1.6 #32: lowering `n` by 1. -/
theorem rubi416r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule38_nondegenerate.conditions
      rule38_nondegenerate.body rule38_nondegenerate.result
      rule38_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule38_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).add_const _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule38_nondegenerate_fractional_real : rule38_nondegenerate.HoldsF .real :=
  rubi416r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule38_nondegenerate_fractional_complex : rule38_nondegenerate.HoldsF .complex :=
  rubi416r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.1.6 #33: lowering `n` by 1. -/
theorem rubi416r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions
      rule39_nondegenerate.body rule39_nondegenerate.result
      rule39_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule39_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule39_nondegenerate_fractional_real : rule39_nondegenerate.HoldsF .real :=
  rubi416r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule39_nondegenerate_fractional_complex : rule39_nondegenerate.HoldsF .complex :=
  rubi416r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

end OSR.Rubi.S4_1_6
