module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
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
public import OSR.Rubi.C1.S1_2_1_2.Proofs6
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rubi.C6.S6_7_8.Proofs2
public import OSR.Rubi.C6.S6_7_8.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.Hyperbolic
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_8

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
       all_goals first | (apply _root_.OSR.Rubi.S1_2_1_2.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def lp37AlgebraBranches_extend (env : String → ℂ) (s : String) : ℂ :=
  if s="e" then 1 else if s="m" then 0 else env s

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- Standard OSR integer membership, applied to the coefficient of the logarithm. -/
def integerRate : Cond := .int (.app2 .mul (.var "b") (.var "d"))

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- The logarithm has either integer frequency or constant input. -/
def branchSafe : Cond := .or integerRate (.eq (.var "n") (.int 0))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- The extra guard expresses integer log frequency or constant log input. -/
def rule3_nondegenerate : CRule := { rule3 with
  id := rule3.id ++ "_nondegenerate"
  conditions := rule3.conditions ++ [branchSafe] }

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- Keep the source expression, replacement and every nonresonance guard. -/
def rubi678r13BranchSafe : CRule :=
  { Toolkit.rubi678r13Nondeg with
    conditions := branchSafe :: Toolkit.rubi678r13Nondeg.conditions }

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

noncomputable def shifted (env : String → ℂ) (s : String) : ℂ :=
  if s = "a" then env "a" + env "b" * Complex.log (-1)
  else if s = "c" then -env "c" else env s

/-- Integer frequency cancels the jump when the logarithm is read using the opposite ray. -/
theorem shift_hyper (a b d w : ℂ) (j : ℤ) (hj : b*d = (j : ℂ)) (hw : w ≠ 0) :
    Interp.complex.fn .sinh (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
      Interp.complex.fn .sinh (d*(a+b*Complex.log w)) ∧
    Interp.complex.fn .cosh (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
      Interp.complex.fn .cosh (d*(a+b*Complex.log w)) := by
  have he :
      Complex.exp (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
        Complex.exp (d*(a+b*Complex.log w)) := by
    have old : d*(a+b*Complex.log w) = d*a + (j:ℂ)*Complex.log w := by rw [← hj]; ring
    have new : d*((a+b*Complex.log (-1))+b*Complex.log (-w)) =
        d*a + ((j:ℂ)*Complex.log (-1)+(j:ℂ)*Complex.log (-w)) := by rw [← hj]; ring
    rw [new, old, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_int_mul,
      Complex.exp_log (by norm_num : (-1:ℂ) ≠ 0), Complex.exp_log (neg_ne_zero.mpr hw),
      Complex.exp_log hw, ← mul_zpow, neg_one_mul, neg_neg]
  change Complex.sinh _ = Complex.sinh _ ∧ Complex.cosh _ = Complex.cosh _
  simp only [Complex.sinh, Complex.cosh, Complex.exp_neg, he, and_self]

/-- Separate branch-neutral specialization. The real parent remains available with its original guards. -/
def rule15_nondegenerate_proposal : CRule :=
  { Toolkit.rubi678r13Nondeg with
    conditions := integerRate :: Toolkit.rubi678r13Nondeg.conditions }

set_option maxHeartbeats 1600000 in
theorem rubi678r13IntegerRate_complex : rule15_nondegenerate_proposal.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) Toolkit.rubi678r13Nondeg.body) at hF
  have hc (g : Cond) (hg : g ∈ Toolkit.rubi678r13Nondeg.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have jj := guards integerRate (List.mem_cons_self ..)
  simp [integerRate, Cond.Holds, Defined, eval] at jj
  obtain ⟨j,hj⟩ := jj
  have ej := (Interp.complex.toInt?_eq _ _).mp hj
  by_cases ht : eval Interp.complex (Function.update env "x" t) Toolkit.logArg ∈ Complex.slitPlane
  · exact Toolkit.rubi678r13Nondeg_complex_onBranch env hc t ht hF
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [Toolkit.rubi678r13Nondeg, Defined, eval, hn] at h
  have hNZ : ∀ᶠ v in 𝓝 t, env "c"*v^n ≠ 0 := by
    filter_upwards [hF] with v hv
    trigSimp [Toolkit.rubi678r13Nondeg, Defined, eval, hn] at hv
    change Interp.complex.lnDefined _
    tauto
  have hs (v : ℂ) (hw : env "c"*v^n ≠ 0) := shift_hyper (env "a") (env "b") (env "d") _ j ej hw
  have hshiftg (g : Cond) (hg : g ∈ Toolkit.rubi678r13Nondeg.conditions) : g.Holds Interp.complex (shifted env) := by
    have hold := hc g hg
    simp [Toolkit.rubi678r13Nondeg] at hg
    rcases hg with rfl | rfl <;> exact hold
  have hray : eval Interp.complex (Function.update (shifted env) "x" t) Toolkit.logArg ∈ Complex.slitPlane := by
    trigSimp [Toolkit.logArg, eval, shifted, hn, neg_mul] at ht ⊢
    exact (Complex.mem_slitPlane_or_neg_mem_slitPlane hNZ.self_of_nhds).resolve_left ht
  have lnEval (w : ℂ) : Interp.complex.ln w = Complex.log w := rfl
  have lnflip (w : ℂ) : Interp.complex.lnDefined (-w) ↔ Interp.complex.lnDefined w :=
    neg_ne_zero
  have sinhDef (w : ℂ) : Interp.complex.fnDefined .sinh w := trivial
  have coshDef (w : ℂ) : Interp.complex.fnDefined .cosh w := trivial
  have hshiftF : ∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update (shifted env) "x" v) Toolkit.rubi678r13Nondeg.body := by
    filter_upwards [hF] with v hv
    trigSimp [rule15_nondegenerate_proposal, Toolkit.rubi678r13Nondeg, Defined, eval, shifted, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  obtain ⟨hd, hh⟩ := Toolkit.rubi678r13Nondeg_complex_onBranch (shifted env) hshiftg t hray hshiftF
  constructor
  · filter_upwards [hd] with v hv
    trigSimp [rule15_nondegenerate_proposal, Toolkit.rubi678r13Nondeg, Defined, eval, shifted, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  · have eqF : eval Interp.complex (Function.update (shifted env) "x" t) Toolkit.rubi678r13Nondeg.body =
        eval Interp.complex (Function.update env "x" t) Toolkit.rubi678r13Nondeg.body := by
      obtain ⟨s,c⟩ := hs t hNZ.self_of_nhds
      trigSimp [Toolkit.rubi678r13Nondeg, eval, shifted, hn, neg_mul, lnEval, s,c]
    rw [eqF] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [hNZ] with v hv
    obtain ⟨s,c⟩ := hs v hv
    trigSimp [rule15_nondegenerate_proposal, Toolkit.rubi678r13Nondeg, eval, shifted, hn, neg_mul, lnEval, s,c]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

noncomputable def reset (env : String → ℂ) (s : String) : ℂ :=
  if s = "a" then env "a" + env "b" * Complex.log (env "c")
  else if s = "c" then 1 else env s

set_option maxHeartbeats 1600000 in
theorem rubi678r13BranchSafe_complex : rubi678r13BranchSafe.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) Toolkit.rubi678r13Nondeg.body) at hF
  have hc (g : Cond) (hg : g ∈ Toolkit.rubi678r13Nondeg.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have disj := guards branchSafe (List.mem_cons_self ..)
  change integerRate.Holds Interp.complex env ∨ (Cond.eq (.var "n") (.int 0)).Holds Interp.complex env at disj
  rcases disj with hi | hz
  · apply rubi678r13IntegerRate_complex env _ t hF
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hi
    · exact hc _ hg
  · have hz' : env "n" = 0 := by simpa [Cond.Holds, Defined, eval] using hz
    have hn : Interp.complex.toInt? (env "n") = some (0 : ℤ) :=
      (Interp.complex.toInt?_eq _ _).mpr (by simpa only [Int.cast_zero] using hz')
    have hlog : Interp.complex.lnDefined (env "c") := by
      have w := hF.self_of_nhds
      trigSimp [Toolkit.rubi678r13Nondeg, Defined, eval, hn] at w
      tauto
    have hone : Interp.complex.lnDefined (1 : ℂ) := one_ne_zero
    have l1 : Interp.complex.ln (1:ℂ) = 0 := Complex.log_one
    have lnEval (w : ℂ) : Interp.complex.ln w = Complex.log w := rfl
    have sinhDef (w : ℂ) : Interp.complex.fnDefined .sinh w := trivial
    have coshDef (w : ℂ) : Interp.complex.fnDefined .cosh w := trivial
    have hcs (g : Cond) (hg : g ∈ Toolkit.rubi678r13Nondeg.conditions) : g.Holds Interp.complex (reset env) := by
      have hold := hc g hg
      simp [Toolkit.rubi678r13Nondeg] at hg
      rcases hg with rfl | rfl <;> exact hold
    have hray : eval Interp.complex (Function.update (reset env) "x" t) Toolkit.logArg ∈ Complex.slitPlane := by
      trigSimp [Toolkit.logArg, eval, reset, hn]
    have hresetF : ∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update (reset env) "x" v) Toolkit.rubi678r13Nondeg.body := by
      filter_upwards [hF] with v hv
      trigSimp [Toolkit.rubi678r13Nondeg, Defined, eval, reset, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    obtain ⟨hd, hh⟩ := Toolkit.rubi678r13Nondeg_complex_onBranch (reset env) hcs t hray hresetF
    constructor
    · filter_upwards [hd] with v hv
      trigSimp [rubi678r13BranchSafe, Toolkit.rubi678r13Nondeg, Defined, eval, reset, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    · have eqF : eval Interp.complex (Function.update (reset env) "x" t) Toolkit.rubi678r13Nondeg.body =
          eval Interp.complex (Function.update env "x" t) Toolkit.rubi678r13Nondeg.body := by
        trigSimp [Toolkit.rubi678r13Nondeg, eval, reset, hn, l1, lnEval]
      rw [eqF] at hh
      apply hh.congr_of_eventuallyEq
      filter_upwards with v
      trigSimp [rubi678r13BranchSafe, Toolkit.rubi678r13Nondeg, eval, reset, hn, l1, lnEval]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule3_nondegenerate_complex : rule3_nondegenerate.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show rule3.conditions[0]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate,rule3])
  have gb := guards branchSafe (by simp [rule3_nondegenerate])
  have gext : ∀ g ∈ rubi678r13BranchSafe.conditions, g.Holds Interp.complex (lp37AlgebraBranches_extend env) := by
    normalise [rule3_nondegenerate,rule3,Toolkit.rubi678r13Nondeg,rubi678r13BranchSafe,branchSafe,integerRate, Cond.Holds, Defined, eval, Interp.complex, lp37AlgebraBranches_extend] at g0 gb ⊢
    tauto
  have src : ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update (lp37AlgebraBranches_extend env) "x" z) rubi678r13BranchSafe.body := by
    filter_upwards [source] with z hz
    normalise [rule3_nondegenerate,rule3,Toolkit.rubi678r13Nondeg,rubi678r13BranchSafe,lp37AlgebraBranches_extend,Defined,eval,Interp.complex] at hz ⊢
    exact hz
  have R := rubi678r13BranchSafe_complex (lp37AlgebraBranches_extend env) gext t src
  simpa [rule3_nondegenerate,rule3,Toolkit.rubi678r13Nondeg,rubi678r13BranchSafe,lp37AlgebraBranches_extend,Defined,eval,Interp.complex] using R

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule3_real : rule3.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule3.conditions rule3.body rule3.result
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule3, Defined, eval, Interp.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have ht := hF.self_of_nhds
  simp [rule3, Defined, eval, Interp.real, i2, im1, hk_n] at ht
  obtain ⟨hpos0, hpos⟩ : (kn < 0 → t ≠ 0) ∧ 0 < env "c" * t ^ kn := by
    first | exact ht | exact ht.1
  have hor : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · exact Or.inl (hpos0 h)
    · exact Or.inr (by omega)
  have hne : env "c" * t ^ kn ≠ 0 := hpos.ne'
  have hL := (Real.hasDerivAt_log hne).comp t ((hasDerivAt_zpow kn t hor).const_mul (env "c"))
  have hkey : t * ((env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1)))) = kn := by
    rcases eq_or_ne t 0 with h0 | h0
    · have h1 : (t : ℝ) ^ kn ≠ 0 := fun h => hne (by rw [h, mul_zero])
      have hk0 : kn = 0 := by
        by_contra hk; rw [h0] at h1; exact h1 (zero_zpow kn hk)
      subst hk0; simp
    · have hc0 : env "c" ≠ 0 := fun h => hne (by rw [h, zero_mul])
      rw [zpow_sub_one₀ h0]
      field_simp
  obtain ⟨Q, hQ, hkQ⟩ : ∃ Q : ℝ, (env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1))) = Q ∧ t * Q = kn :=
    ⟨_, rfl, hkey⟩
  rw [hQ] at hL
  have hθ := ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
  have hS := (Real.hasDerivAt_sinh _).comp t hθ
  have hC := (Real.hasDerivAt_cosh _).comp t hθ
  have hcd := hc _ (List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at hcd
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule3, Defined, eval, Interp.real, i2, im1, hk_n] at hw ⊢
    tauto
  · have hF0 := ((((hasDerivAt_id t).mul (Real.hasDerivAt_sinh _ |>.comp t hθ)).neg).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -1)⁻¹).add
      ((((hasDerivAt_id t).const_mul (env "b" * env "d" * env "n")).mul (Real.hasDerivAt_cosh _ |>.comp t hθ)).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -1)⁻¹)
    convert hF0 using 1
    · funext v; simp [rule3, eval, Interp.real, i2, im1, hk_n, Function.comp_def]; try (first | ring1 | simp | (left; ring1))
    · simp [rule3, eval, Interp.real, i2, im1, hk_n, Function.comp_def]
      have hr := Real.cosh_sq_sub_sinh_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn)))
      generalize Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = S at *
      generalize Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = C at *
      rw [hkn] at hcd ⊢
      have hK : env "d" ^ 2 * env "b" ^ 2 * (kn : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      have hK' : env "b" ^ 2 * env "d" ^ 2 * (kn : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      field_simp
      linear_combination (0) * hr + (-env "b"*env "d"*(-C + S*env "b"*env "d"*(kn:ℝ))) * hkQ

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  intro env guards t source
  apply rule3_real env _ t source
  exact fun g hg => guards g (List.mem_append_left _ hg)

/-- The extra guard expresses integer log frequency or constant log input. -/
def rule4_nondegenerate : CRule := { rule4 with
  id := rule4.id ++ "_nondegenerate"
  conditions := rule4.conditions ++ [branchSafe] }

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- Keep the source expression, replacement and every nonresonance guard. -/
def rubi678r14BranchSafe : CRule :=
  { Toolkit.rubi678r14Nondeg with
    conditions := branchSafe :: Toolkit.rubi678r14Nondeg.conditions }

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- Separate branch-neutral specialization. The real parent remains available with its original guards. -/
def rule16_nondegenerate_proposal : CRule :=
  { Toolkit.rubi678r14Nondeg with
    conditions := integerRate :: Toolkit.rubi678r14Nondeg.conditions }

set_option maxHeartbeats 1600000 in
theorem rubi678r14IntegerRate_complex : rule16_nondegenerate_proposal.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) Toolkit.rubi678r14Nondeg.body) at hF
  have hc (g : Cond) (hg : g ∈ Toolkit.rubi678r14Nondeg.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have jj := guards integerRate (List.mem_cons_self ..)
  simp [integerRate, Cond.Holds, Defined, eval] at jj
  obtain ⟨j,hj⟩ := jj
  have ej := (Interp.complex.toInt?_eq _ _).mp hj
  by_cases ht : eval Interp.complex (Function.update env "x" t) Toolkit.logArg ∈ Complex.slitPlane
  · exact Toolkit.rubi678r14Nondeg_complex_onBranch env hc t ht hF
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [Toolkit.rubi678r14Nondeg, Defined, eval, hn] at h
  have hNZ : ∀ᶠ v in 𝓝 t, env "c"*v^n ≠ 0 := by
    filter_upwards [hF] with v hv
    trigSimp [Toolkit.rubi678r14Nondeg, Defined, eval, hn] at hv
    change Interp.complex.lnDefined _
    tauto
  have hs (v : ℂ) (hw : env "c"*v^n ≠ 0) := shift_hyper (env "a") (env "b") (env "d") _ j ej hw
  have hshiftg (g : Cond) (hg : g ∈ Toolkit.rubi678r14Nondeg.conditions) : g.Holds Interp.complex (shifted env) := by
    have hold := hc g hg
    simp [Toolkit.rubi678r14Nondeg] at hg
    rcases hg with rfl | rfl <;> exact hold
  have hray : eval Interp.complex (Function.update (shifted env) "x" t) Toolkit.logArg ∈ Complex.slitPlane := by
    trigSimp [Toolkit.logArg, eval, shifted, hn, neg_mul] at ht ⊢
    exact (Complex.mem_slitPlane_or_neg_mem_slitPlane hNZ.self_of_nhds).resolve_left ht
  have lnEval (w : ℂ) : Interp.complex.ln w = Complex.log w := rfl
  have lnflip (w : ℂ) : Interp.complex.lnDefined (-w) ↔ Interp.complex.lnDefined w :=
    neg_ne_zero
  have sinhDef (w : ℂ) : Interp.complex.fnDefined .sinh w := trivial
  have coshDef (w : ℂ) : Interp.complex.fnDefined .cosh w := trivial
  have hshiftF : ∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update (shifted env) "x" v) Toolkit.rubi678r14Nondeg.body := by
    filter_upwards [hF] with v hv
    trigSimp [rule16_nondegenerate_proposal, Toolkit.rubi678r14Nondeg, Defined, eval, shifted, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  obtain ⟨hd, hh⟩ := Toolkit.rubi678r14Nondeg_complex_onBranch (shifted env) hshiftg t hray hshiftF
  constructor
  · filter_upwards [hd] with v hv
    trigSimp [rule16_nondegenerate_proposal, Toolkit.rubi678r14Nondeg, Defined, eval, shifted, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  · have eqF : eval Interp.complex (Function.update (shifted env) "x" t) Toolkit.rubi678r14Nondeg.body =
        eval Interp.complex (Function.update env "x" t) Toolkit.rubi678r14Nondeg.body := by
      obtain ⟨s,c⟩ := hs t hNZ.self_of_nhds
      trigSimp [Toolkit.rubi678r14Nondeg, eval, shifted, hn, neg_mul, lnEval, s,c]
    rw [eqF] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [hNZ] with v hv
    obtain ⟨s,c⟩ := hs v hv
    trigSimp [rule16_nondegenerate_proposal, Toolkit.rubi678r14Nondeg, eval, shifted, hn, neg_mul, lnEval, s,c]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1600000 in
theorem rubi678r14BranchSafe_complex : rubi678r14BranchSafe.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) Toolkit.rubi678r14Nondeg.body) at hF
  have hc (g : Cond) (hg : g ∈ Toolkit.rubi678r14Nondeg.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have disj := guards branchSafe (List.mem_cons_self ..)
  change integerRate.Holds Interp.complex env ∨ (Cond.eq (.var "n") (.int 0)).Holds Interp.complex env at disj
  rcases disj with hi | hz
  · apply rubi678r14IntegerRate_complex env _ t hF
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hi
    · exact hc _ hg
  · have hz' : env "n" = 0 := by simpa [Cond.Holds, Defined, eval] using hz
    have hn : Interp.complex.toInt? (env "n") = some (0 : ℤ) :=
      (Interp.complex.toInt?_eq _ _).mpr (by simpa only [Int.cast_zero] using hz')
    have hlog : Interp.complex.lnDefined (env "c") := by
      have w := hF.self_of_nhds
      trigSimp [Toolkit.rubi678r14Nondeg, Defined, eval, hn] at w
      tauto
    have hone : Interp.complex.lnDefined (1 : ℂ) := one_ne_zero
    have l1 : Interp.complex.ln (1:ℂ) = 0 := Complex.log_one
    have lnEval (w : ℂ) : Interp.complex.ln w = Complex.log w := rfl
    have sinhDef (w : ℂ) : Interp.complex.fnDefined .sinh w := trivial
    have coshDef (w : ℂ) : Interp.complex.fnDefined .cosh w := trivial
    have hcs (g : Cond) (hg : g ∈ Toolkit.rubi678r14Nondeg.conditions) : g.Holds Interp.complex (reset env) := by
      have hold := hc g hg
      simp [Toolkit.rubi678r14Nondeg] at hg
      rcases hg with rfl | rfl <;> exact hold
    have hray : eval Interp.complex (Function.update (reset env) "x" t) Toolkit.logArg ∈ Complex.slitPlane := by
      trigSimp [Toolkit.logArg, eval, reset, hn]
    have hresetF : ∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update (reset env) "x" v) Toolkit.rubi678r14Nondeg.body := by
      filter_upwards [hF] with v hv
      trigSimp [Toolkit.rubi678r14Nondeg, Defined, eval, reset, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    obtain ⟨hd, hh⟩ := Toolkit.rubi678r14Nondeg_complex_onBranch (reset env) hcs t hray hresetF
    constructor
    · filter_upwards [hd] with v hv
      trigSimp [rubi678r14BranchSafe, Toolkit.rubi678r14Nondeg, Defined, eval, reset, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    · have eqF : eval Interp.complex (Function.update (reset env) "x" t) Toolkit.rubi678r14Nondeg.body =
          eval Interp.complex (Function.update env "x" t) Toolkit.rubi678r14Nondeg.body := by
        trigSimp [Toolkit.rubi678r14Nondeg, eval, reset, hn, l1, lnEval]
      rw [eqF] at hh
      apply hh.congr_of_eventuallyEq
      filter_upwards with v
      trigSimp [rubi678r14BranchSafe, Toolkit.rubi678r14Nondeg, eval, reset, hn, l1, lnEval]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule4_nondegenerate_complex : rule4_nondegenerate.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show rule4.conditions[0]! ∈ rule4_nondegenerate.conditions by simp [rule4_nondegenerate,rule4])
  have gb := guards branchSafe (by simp [rule4_nondegenerate])
  have gext : ∀ g ∈ rubi678r14BranchSafe.conditions, g.Holds Interp.complex (lp37AlgebraBranches_extend env) := by
    normalise [rule4_nondegenerate,rule4,Toolkit.rubi678r14Nondeg,rubi678r14BranchSafe,branchSafe,integerRate, Cond.Holds, Defined, eval, Interp.complex, lp37AlgebraBranches_extend] at g0 gb ⊢
    tauto
  have src : ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update (lp37AlgebraBranches_extend env) "x" z) rubi678r14BranchSafe.body := by
    filter_upwards [source] with z hz
    normalise [rule4_nondegenerate,rule4,Toolkit.rubi678r14Nondeg,rubi678r14BranchSafe,lp37AlgebraBranches_extend,Defined,eval,Interp.complex] at hz ⊢
    exact hz
  have R := rubi678r14BranchSafe_complex (lp37AlgebraBranches_extend env) gext t src
  simpa [rule4_nondegenerate,rule4,Toolkit.rubi678r14Nondeg,rubi678r14BranchSafe,lp37AlgebraBranches_extend,Defined,eval,Interp.complex] using R

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule4_real : rule4.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule4.conditions rule4.body rule4.result
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule4, Defined, eval, Interp.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have ht := hF.self_of_nhds
  simp [rule4, Defined, eval, Interp.real, i2, im1, hk_n] at ht
  obtain ⟨hpos0, hpos⟩ : (kn < 0 → t ≠ 0) ∧ 0 < env "c" * t ^ kn := by
    first | exact ht | exact ht.1
  have hor : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · exact Or.inl (hpos0 h)
    · exact Or.inr (by omega)
  have hne : env "c" * t ^ kn ≠ 0 := hpos.ne'
  have hL := (Real.hasDerivAt_log hne).comp t ((hasDerivAt_zpow kn t hor).const_mul (env "c"))
  have hkey : t * ((env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1)))) = kn := by
    rcases eq_or_ne t 0 with h0 | h0
    · have h1 : (t : ℝ) ^ kn ≠ 0 := fun h => hne (by rw [h, mul_zero])
      have hk0 : kn = 0 := by
        by_contra hk; rw [h0] at h1; exact h1 (zero_zpow kn hk)
      subst hk0; simp
    · have hc0 : env "c" ≠ 0 := fun h => hne (by rw [h, zero_mul])
      rw [zpow_sub_one₀ h0]
      field_simp
  obtain ⟨Q, hQ, hkQ⟩ : ∃ Q : ℝ, (env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1))) = Q ∧ t * Q = kn :=
    ⟨_, rfl, hkey⟩
  rw [hQ] at hL
  have hθ := ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
  have hS := (Real.hasDerivAt_sinh _).comp t hθ
  have hC := (Real.hasDerivAt_cosh _).comp t hθ
  have hcd := hc _ (List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at hcd
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule4, Defined, eval, Interp.real, i2, im1, hk_n] at hw ⊢
    tauto
  · have hF0 := ((((hasDerivAt_id t).mul (Real.hasDerivAt_cosh _ |>.comp t hθ)).neg).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -1)⁻¹).add
      ((((hasDerivAt_id t).const_mul (env "b" * env "d" * env "n")).mul (Real.hasDerivAt_sinh _ |>.comp t hθ)).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -1)⁻¹)
    convert hF0 using 1
    · funext v; simp [rule4, eval, Interp.real, i2, im1, hk_n, Function.comp_def]; try (first | ring1 | simp | (left; ring1))
    · simp [rule4, eval, Interp.real, i2, im1, hk_n, Function.comp_def]
      have hr := Real.cosh_sq_sub_sinh_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn)))
      generalize Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = S at *
      generalize Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = C at *
      rw [hkn] at hcd ⊢
      have hK : env "d" ^ 2 * env "b" ^ 2 * (kn : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      have hK' : env "b" ^ 2 * env "d" ^ 2 * (kn : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      field_simp
      linear_combination (0) * hr + (-env "b"*env "d"*(C*env "b"*env "d"*(kn:ℝ) - S)) * hkQ

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := by
  intro env guards t source
  apply rule4_real env _ t source
  exact fun g hg => guards g (List.mem_append_left _ hg)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem lp37AlgebraHyper_hs : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

noncomputable def logEnv (s : String) : ℂ :=
  if s="b" then 2⁻¹ else if s ∈ ["c","d","n"] then 1 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs : tactic
macro_rules
  | `(tactic| normalise [$xs,*]) => `(tactic| first | solve | simp [$xs,*] | (simp [$xs,*] <;> norm_num))

/-- counterexample: Both source powers are defined near −1. The principal logarithm has limiting values ±πi. Hyperbolic sine at half those arguments has opposite values; the result has two distinct limits. -/
theorem rule3_counterexample_complex : ¬ rule3.Holds .complex := by
  intro rule
  have guards : ∀ g ∈ rule3.conditions, g.Holds Interp.complex logEnv := by
    normalise [rule3,Cond.Holds,Defined,eval,Interp.complex,logEnv]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update logEnv "x" z) rule3.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℂ)≠0 by norm_num)] with z hz
    normalise [rule3,Defined,eval,Interp.complex,logEnv,hz]
  have hc := ((rule logEnv guards (-1) dom).2).continuousAt
  let P (p : ℂ × ℂ) := (-p.1*Complex.sinh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹ +
    ((2:ℂ)⁻¹*p.1*Complex.cosh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹
  have rep : (fun z : ℂ => eval Interp.complex (Function.update logEnv "x" z) rule3.result) = fun z => P (z,Complex.log z) := by
    funext z
    normalise [rule3,P,logEnv,eval,Interp.complex]
  change ContinuousAt (fun z : ℂ => eval Interp.complex (Function.update logEnv "x" z) rule3.result) (-1) at hc
  rw [rep] at hc
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg,Complex.sinh_neg,Complex.cosh_neg,Toolkit.complex_cosh_half_pi_mul_I,lp37AlgebraHyper_hs] at eq
  apply Complex.I_ne_zero
  linear_combination (-3/8:ℂ)*eq

/-- counterexample: Both source powers are defined near −1. The principal logarithm has limiting values ±πi. Hyperbolic sine at half those arguments has opposite values; the result has two distinct limits. -/
theorem rule4_counterexample_complex : ¬ rule4.Holds .complex := by
  intro rule
  have guards : ∀ g ∈ rule4.conditions, g.Holds Interp.complex logEnv := by
    normalise [rule4,Cond.Holds,Defined,eval,Interp.complex,logEnv]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update logEnv "x" z) rule4.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℂ)≠0 by norm_num)] with z hz
    normalise [rule4,Defined,eval,Interp.complex,logEnv,hz]
  have hc := ((rule logEnv guards (-1) dom).2).continuousAt
  let P (p : ℂ × ℂ) := (-p.1*Complex.cosh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹ +
    ((2:ℂ)⁻¹*p.1*Complex.sinh (2⁻¹*p.2))*(-3/4:ℂ)⁻¹
  have rep : (fun z : ℂ => eval Interp.complex (Function.update logEnv "x" z) rule4.result) = fun z => P (z,Complex.log z) := by
    funext z
    normalise [rule4,P,logEnv,eval,Interp.complex]
  change ContinuousAt (fun z : ℂ => eval Interp.complex (Function.update logEnv "x" z) rule4.result) (-1) at hc
  rw [rep] at hc
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg,Complex.sinh_neg,Complex.cosh_neg,Toolkit.complex_cosh_half_pi_mul_I,lp37AlgebraHyper_hs] at eq
  apply Complex.I_ne_zero
  linear_combination (3/4:ℂ)*eq

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- `S6_7_8.rule27`, stated through its shared definition. -/
def rule27 : CRule := { Lp52LogWeights.sinhRule with
  conditions := OSR.Lp52LogWeights.sinhRule.conditions ++
    [.ne (.var "h") (.int 0), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "m") (.int 0), .ne (.var "q") (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "n") (.int 0)] }

/-- `S6_7_8.rule28`, stated through its shared definition. -/
def rule28 : CRule := { Lp52LogWeights.coshRule with
  conditions := OSR.Lp52LogWeights.coshRule.conditions ++
    [.ne (.var "h") (.int 0), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "m") (.int 0), .ne (.var "q") (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "n") (.int 0)] }

end

section
open OSR OSR.Calculus

theorem real_expansion (sh : Bool) : Lp52LogWeights.Expansion Interp.real sh := by
  intro a b d y k e pos
  change 0<y at pos
  have posE := Toolkit.scaleR a b d y k e pos
  have negE := Toolkit.scaleR a b (-d) y (-k) (by push_cast;linear_combination -e) pos
  simp only [neg_mul,mul_neg] at negE
  cases sh <;> simp only [Interp.real,Bool.false_eq_true,ite_false,ite_true,Lp52LogWeights.signVal,neg_mul,
    Real.sinh_eq,Real.cosh_eq] <;> rw [posE,negE] <;> ring

theorem complex_expansion (sh : Bool) : Lp52LogWeights.Expansion Interp.complex sh := by
  intro a b d y k e nz
  change y≠0 at nz
  have posE := Toolkit.scaleC a b d y k e nz
  have negE := Toolkit.scaleC a b (-d) y (-k) (by push_cast;linear_combination -e) nz
  simp only [neg_mul,mul_neg] at negE
  cases sh <;> simp only [Interp.complex,Bool.false_eq_true,ite_false,ite_true,Lp52LogWeights.signVal,neg_mul,
    Complex.sinh,Complex.cosh] <;> rw [posE,negE] <;> ring

/-- `S6_7_8.rule27_nondegenerate`, stated through its shared definition. -/
def rule27_nondegenerate : CRule := Lp52LogWeights.sinhFixed

theorem rule27_nondegenerate_real : rule27_nondegenerate.Holds .real := by
  show Lp52LogWeights.sinhFixed.Holds .real
  exact Lp52LogWeights.transfer .real true (real_expansion true) (fun _ h => h.ne')

/-- `S6_7_8.rule28_nondegenerate`, stated through its shared definition. -/
def rule28_nondegenerate : CRule := Lp52LogWeights.coshFixed

theorem rule28_nondegenerate_real : rule28_nondegenerate.Holds .real := by
  show Lp52LogWeights.coshFixed.Holds .real
  exact Lp52LogWeights.transfer .real false (real_expansion false) (fun _ h => h.ne')

theorem rule27_nondegenerate_complex : rule27_nondegenerate.Holds .complex := by
  show Lp52LogWeights.sinhFixed.Holds .complex
  exact Lp52LogWeights.transfer .complex true (complex_expansion true) (fun _ h => h)

theorem rule28_nondegenerate_complex : rule28_nondegenerate.Holds .complex := by
  show Lp52LogWeights.coshFixed.Holds .complex
  exact Lp52LogWeights.transfer .complex false (complex_expansion false) (fun _ h => h)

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem nextMiscLogCuts_hs : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

/-- `S6_7_8.rule15_nondegenerate`, stated through its shared definition. -/
def rule15_nondegenerate : CRule := Toolkit.rubi678r13Nondeg

/-- counterexample: The source admits a neighbourhood crossing the principal logarithm cut. The result is discontinuous there, as witnessed by OSR.NextMisc.rubi678r13Nondeg_counterexample_complex. -/
theorem rule15_nondegenerate_counterexample_complex : ¬ rule15_nondegenerate.Holds .complex := by
  show ¬ Toolkit.rubi678r13Nondeg.Holds .complex
  show ¬ AntiderivHoldsUnder Interp.complex "x" Toolkit.rubi678r13Nondeg.conditions Toolkit.rubi678r13Nondeg.body Toolkit.rubi678r13Nondeg.result
  let env : String → ℂ := fun s => if s="b" then (2:ℂ)⁻¹ else if s="c" ∨ s="d" ∨ s="e" ∨ s="n" then 1 else 0
  have in1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ Toolkit.rubi678r13Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [Toolkit.rubi678r13Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, in1, i0, i1, i2]
  have nonzero : ∀ᶠ w in 𝓝 (-1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined Interp.complex (Function.update env "x" w) Toolkit.rubi678r13Nondeg.body := by
    filter_upwards [nonzero] with w hw
    norm_num [Toolkit.rubi678r13Nondeg, Defined, eval, Interp.complex, env, in1, i0, i1, i2, hw]
  have hc := (rule env guards (-1) hdom).2.continuousAt
  let P : ℂ × ℂ → ℂ := fun z => (4/3)*z.1*Complex.sinh ((2:ℂ)⁻¹*z.2) -
    (2/3)*z.1*Complex.cosh ((2:ℂ)⁻¹*z.2)
  have rep : (fun w : ℂ => eval Interp.complex (Function.update env "x" w) Toolkit.rubi678r13Nondeg.result) =
      fun w => P (w, Complex.log w) := by
    funext w
    simp [P, Toolkit.rubi678r13Nondeg, eval, Interp.complex, env, in1, i1, i2]
    ring
  rw [rep] at hc
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg, Complex.sinh_neg, Complex.cosh_neg, nextMiscLogCuts_hs, Toolkit.complex_cosh_half_pi_mul_I] at eq
  apply Complex.I_ne_zero
  linear_combination (-3/8 : ℂ)*eq

/-- `S6_7_8.rule16_nondegenerate`, stated through its shared definition. -/
def rule16_nondegenerate : CRule := Toolkit.rubi678r14Nondeg

/-- counterexample: The source admits a neighbourhood crossing the principal logarithm cut. The result is discontinuous there, as witnessed by OSR.NextMisc.rubi678r14Nondeg_counterexample_complex. -/
theorem rule16_nondegenerate_counterexample_complex : ¬ rule16_nondegenerate.Holds .complex := by
  show ¬ Toolkit.rubi678r14Nondeg.Holds .complex
  show ¬ AntiderivHoldsUnder Interp.complex "x" Toolkit.rubi678r14Nondeg.conditions Toolkit.rubi678r14Nondeg.body Toolkit.rubi678r14Nondeg.result
  let env : String → ℂ := fun s => if s="b" then (2:ℂ)⁻¹ else if s="c" ∨ s="d" ∨ s="e" ∨ s="n" then 1 else 0
  have in1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ Toolkit.rubi678r14Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [Toolkit.rubi678r14Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, in1, i0, i1, i2]
  have nonzero : ∀ᶠ w in 𝓝 (-1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined Interp.complex (Function.update env "x" w) Toolkit.rubi678r14Nondeg.body := by
    filter_upwards [nonzero] with w hw
    norm_num [Toolkit.rubi678r14Nondeg, Defined, eval, Interp.complex, env, in1, i0, i1, i2, hw]
  have hc := (rule env guards (-1) hdom).2.continuousAt
  let P : ℂ × ℂ → ℂ := fun z => (4/3)*z.1*Complex.cosh ((2:ℂ)⁻¹*z.2) -
    (2/3)*z.1*Complex.sinh ((2:ℂ)⁻¹*z.2)
  have rep : (fun w : ℂ => eval Interp.complex (Function.update env "x" w) Toolkit.rubi678r14Nondeg.result) =
      fun w => P (w, Complex.log w) := by
    funext w
    simp [P, Toolkit.rubi678r14Nondeg, eval, Interp.complex, env, in1, i1, i2]
    ring
  rw [rep] at hc
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [mul_neg, Complex.sinh_neg, Complex.cosh_neg, nextMiscLogCuts_hs, Toolkit.complex_cosh_half_pi_mul_I] at eq
  apply Complex.I_ne_zero
  linear_combination (3/4 : ℂ)*eq

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_8_r15 with non-degeneracy conditions (numerically checked) -/
def rule17_nondegenerate : CRule where
  id := "integration.rubi_6_7_8_r15_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9831
  description := "RUBI 6.7.8 #15"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:15" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#15"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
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
theorem rule17_nondegenerate_real : rule17_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule17_nondegenerate.conditions rule17_nondegenerate.body rule17_nondegenerate.result rule17_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rule17_nondegenerate.result) (rule17_nondegenerate.integrals[0]!.2) (lastCoefficient rule17_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule17_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule17_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rule17_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "m" + (1))) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : Interp.real.toInt? ((env "p" + (-1))) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u4 : Interp.real.toInt? ((env "p" + -1)) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u5 : Interp.real.toInt? (((env "p" + -1) + (-1))) = some (p - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u6 : Interp.real.toInt? ((env "p" + -2)) = some (p - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g1 := hc (.gt (.var "p") (.int 1)) (by simp [rule17_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g1
  have G1 : ((1):ℤ) < p := by
    change ((1):ℝ) < env "p" at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule17_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g2
  have g3 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule17_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g3
  have hd := hF.self_of_nhds
  trigSimp [rule17_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : 0 < env "c"*t^n := by change Interp.real.lnDefined _; clear * - hd; tauto
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).2
  have hlnOk : Calc.real.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "e" * t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : p<0 → (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S2 : (p - 2)<0 → (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S2 : (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 2) := by by_cases h : (p - 2)<0; exact Or.inl (nd1S2 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S2 od1S2
  have nd1S3 : (p - 1)<0 → (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S3 : (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 1) := by by_cases h : (p - 1)<0; exact Or.inl (nd1S3 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S3 od1S3
  have nd1S4 : p<0 → (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule17_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rule17_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rule17_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rule17_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rule17_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigSimp [rule17_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef, d]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply consecutive
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := consecutive_deriv t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    have sP0 : (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1) = (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2)*(Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-2+1=p-1 by omega] using consecutive (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) (p-2) (Or.inr (by omega))
    have sP1 : (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^p = (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1)*(Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-1+1=p by omega] using consecutive (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) (p-1) (Or.inr (by omega))
    have hyp : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^2 - (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [sP1,sP0]
    generalize (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2) = P
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight hyp ⊢
    have hE : env "e" ≠ 0 := by intro he; simp [he] at g3
    have hD : env "d"^2 * env "b"^2 * env "p"^2 * env "n"^2 + -(env "m"+1)^2 ≠ 0 := by intro h; apply g2; linear_combination h
    field_simp
    field_simp [hE,hD]
    clear * - weight hyp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_8_r16 with non-degeneracy conditions (numerically checked) -/
def rule18_nondegenerate : CRule where
  id := "integration.rubi_6_7_8_r16_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9832
  description := "RUBI 6.7.8 #16"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:16" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#16"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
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
theorem rule18_nondegenerate_real : rule18_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule18_nondegenerate.conditions rule18_nondegenerate.body rule18_nondegenerate.result rule18_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rule18_nondegenerate.result) (rule18_nondegenerate.integrals[0]!.2) (lastCoefficient rule18_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule18_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule18_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rule18_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "m" + (1))) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : Interp.real.toInt? ((env "p" + (-1))) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u4 : Interp.real.toInt? ((env "p" + -1)) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u5 : Interp.real.toInt? (((env "p" + -1) + (-1))) = some (p - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u6 : Interp.real.toInt? ((env "p" + -2)) = some (p - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g1 := hc (.gt (.var "p") (.int 1)) (by simp [rule18_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g1
  have G1 : ((1):ℤ) < p := by
    change ((1):ℝ) < env "p" at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule18_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g2
  have g3 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule18_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g3
  have hd := hF.self_of_nhds
  trigSimp [rule18_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : 0 < env "c"*t^n := by change Interp.real.lnDefined _; clear * - hd; tauto
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).2
  have hlnOk : Calc.real.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "e" * t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : p<0 → (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S2 : (p - 2)<0 → (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S2 : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 2) := by by_cases h : (p - 2)<0; exact Or.inl (nd1S2 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S2 od1S2
  have nd1S3 : (p - 1)<0 → (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S3 : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 1) := by by_cases h : (p - 1)<0; exact Or.inl (nd1S3 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S3 od1S3
  have nd1S4 : p<0 → (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule18_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rule18_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rule18_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rule18_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rule18_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigSimp [rule18_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef, d]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply consecutive
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := consecutive_deriv t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    have sP0 : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1) = (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2)*(Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-2+1=p-1 by omega] using consecutive (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) (p-2) (Or.inr (by omega))
    have sP1 : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^p = (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1)*(Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-1+1=p by omega] using consecutive (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n))))))))) (p-1) (Or.inr (by omega))
    have hyp : (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^2 - (Interp.real.fn .sinh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [sP1,sP0]
    generalize (Interp.real.fn .cosh ((env "d" * (env "a" + (env "b" * Interp.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2) = P
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight hyp ⊢
    have hE : env "e" ≠ 0 := by intro he; simp [he] at g3
    have hD : env "d"^2 * env "b"^2 * env "p"^2 * env "n"^2 + -(env "m"+1)^2 ≠ 0 := by intro h; apply g2; linear_combination h
    field_simp
    field_simp [hE,hD]
    clear * - weight hyp
    grobner

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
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
theorem rule15_nondegenerate_real : rule15_nondegenerate.Holds .real := by
  show Toolkit.rubi678r13Nondeg.Holds .real
  show AntiderivHoldsUnder Interp.real "x" Toolkit.rubi678r13Nondeg.conditions Toolkit.rubi678r13Nondeg.body Toolkit.rubi678r13Nondeg.result
  refine antideriv_open Calc.real _ _ ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [Toolkit.rubi678r13Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [Toolkit.rubi678r13Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "m" + (1))) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [Toolkit.rubi678r13Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g1 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [Toolkit.rubi678r13Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g1
  have hd := hF.self_of_nhds
  trigSimp [Toolkit.rubi678r13Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : 0 < env "c"*t^n := by change Interp.real.lnDefined _; clear * - hd; tauto
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).2
  have hlnOk : Calc.real.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [Toolkit.rubi678r13Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [Toolkit.rubi678r13Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigSimp [Toolkit.rubi678r13Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef, d]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply consecutive
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := consecutive_deriv t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight ⊢
    field_simp
    grobner

set_option maxHeartbeats 1600000 in
theorem rule16_nondegenerate_real : rule16_nondegenerate.Holds .real := by
  show Toolkit.rubi678r14Nondeg.Holds .real
  show AntiderivHoldsUnder Interp.real "x" Toolkit.rubi678r14Nondeg.conditions Toolkit.rubi678r14Nondeg.body Toolkit.rubi678r14Nondeg.result
  refine antideriv_open Calc.real _ _ ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [Toolkit.rubi678r14Nondeg, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [Toolkit.rubi678r14Nondeg, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "m" + (1))) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [Toolkit.rubi678r14Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g1 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [Toolkit.rubi678r14Nondeg])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g1
  have hd := hF.self_of_nhds
  trigSimp [Toolkit.rubi678r14Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : 0 < env "c"*t^n := by change Interp.real.lnDefined _; clear * - hd; tauto
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).2
  have hlnOk : Calc.real.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [Toolkit.rubi678r14Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [Toolkit.rubi678r14Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigSimp [Toolkit.rubi678r14Nondeg, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef, d]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply consecutive
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := consecutive_deriv t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight ⊢
    field_simp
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

set_option maxHeartbeats 1000000 in
theorem rule5_real : rule5.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule5.conditions rule5.body rule5.result rule5.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule5, Defined, eval, Interp.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule5, Defined, eval, Interp.real, hk_n, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p2 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p3 : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp [Cond.Holds, Defined, eval, Interp.real, hkp] at h; exact_mod_cast h
  have ht := hF.self_of_nhds
  simp [rule5, Defined, eval, Interp.real, i2, im1, hk_n, hk_p, p1, p2, p3, p4] at ht
  obtain ⟨hpos0, hpos⟩ : (kn < 0 → t ≠ 0) ∧ 0 < env "c" * t ^ kn := by
    first | exact ht | exact ht.1
  have hor : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · exact Or.inl (hpos0 h)
    · exact Or.inr (by omega)
  have hne : env "c" * t ^ kn ≠ 0 := hpos.ne'
  have hL := (Real.hasDerivAt_log hne).comp t ((hasDerivAt_zpow kn t hor).const_mul (env "c"))
  have hkey : t * ((env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1)))) = kn := by
    rcases eq_or_ne t 0 with h0 | h0
    · have h1 : (t : ℝ) ^ kn ≠ 0 := fun h => hne (by rw [h, mul_zero])
      have hk0 : kn = 0 := by
        by_contra hk; rw [h0] at h1; exact h1 (zero_zpow kn hk)
      subst hk0; simp
    · have hc0 : env "c" ≠ 0 := fun h => hne (by rw [h, zero_mul])
      rw [zpow_sub_one₀ h0]
      field_simp
  obtain ⟨Q, hQ, hkQ⟩ : ∃ Q : ℝ, (env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1))) = Q ∧ t * Q = kn :=
    ⟨_, rfl, hkey⟩
  rw [hQ] at hL
  have hθ := ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
  have hS := (Real.hasDerivAt_sinh _).comp t hθ
  have hC := (Real.hasDerivAt_cosh _).comp t hθ
  have hcd := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at hcd
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule5, Defined, eval, Interp.real, i2, im1, hk_n, hk_p, p1, p2, p3, p4] at hw ⊢
    have : ¬ kp - 2 < 0 := by omega
    have : ¬ kp < 2 := by omega
    have : ¬ kp ≤ 1 := by omega
    have : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
    first | tauto | simp_all
  · filter_upwards [hF] with w hw
    simp [rule5, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, hk_p, p1, p2, p3, p4] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    have : ¬ kp ≤ 1 := by omega
    have : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
    first | tauto | simp_all
  · simp only [rule5, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t (Real.hasDerivAt_sinh _ |>.comp t hθ)
    have hSq := (hasDerivAt_zpow (kp - 1) _ (Or.inr (by omega))).comp t (Real.hasDerivAt_sinh _ |>.comp t hθ)
    have hF0 := (((((hasDerivAt_id t).mul hSp).neg).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + -1)⁻¹).add
      (((((hasDerivAt_id t).const_mul (env "b" * env "d" * env "n" * env "p")).mul (Real.hasDerivAt_cosh _ |>.comp t hθ)).mul hSq).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + -1)⁻¹)).add
      (hΦ.const_mul (-(env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1)) * (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + -1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rule5, eval, recEnv, Interp.real, i2, im1, hk_n, hk_p, p1, p2, p3, p4, Function.comp_def]; try (first | ring1 | simp | (left; ring1))
    · simp [rule5, eval, Interp.real, i2, im1, hk_n, hk_p, p1, p2, p3, p4, Function.comp_def]
      have hr := Real.cosh_sq_sub_sinh_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn)))
      have e1 : Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ (kp - 1) = Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ (kp - 2) * Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) := by
        rw [show kp - 1 = (kp - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
      have e2 : Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ kp = Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ (kp - 2) * Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ 2 := by
        conv_lhs => rw [show kp = (kp - 2) + 2 by ring]
        rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
      rw [show kp - 1 - 1 = kp - 2 by ring, e1, e2]
      generalize Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ (kp - 2) = P
      generalize Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = S at *
      generalize Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = C at *
      rw [hkn, hkp] at hcd ⊢
      have hK : env "d" ^ 2 * env "b" ^ 2 * (kn : ℝ) ^ 2 * (kp : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      have hK' : env "b" ^ 2 * env "d" ^ 2 * (kn : ℝ) ^ 2 * (kp : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      have hK'' : (kp : ℝ) ^ 2 * env "d" ^ 2 * env "b" ^ 2 * (kn : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      field_simp
      linear_combination (-P*Q*env "b"^2*env "d"^2*(kn:ℝ)*(kp:ℝ)*t*((kp:ℝ) - 1)) * hr + (-P*env "b"*env "d"*(kp:ℝ)*(-C*S + S^2*env "b"*env "d"*(kn:ℝ)*(kp:ℝ) + env "b"*env "d"*(kn:ℝ)*(kp:ℝ) - env "b"*env "d"*(kn:ℝ))) * hkQ

set_option maxHeartbeats 1000000 in
theorem rule6_real : rule6.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule6.conditions rule6.body rule6.result rule6.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule6, Defined, eval, Interp.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule6, Defined, eval, Interp.real, hk_n, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p2 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p3 : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp [Cond.Holds, Defined, eval, Interp.real, hkp] at h; exact_mod_cast h
  have ht := hF.self_of_nhds
  simp [rule6, Defined, eval, Interp.real, i2, im1, hk_n, hk_p, p1, p2, p3, p4] at ht
  obtain ⟨hpos0, hpos⟩ : (kn < 0 → t ≠ 0) ∧ 0 < env "c" * t ^ kn := by
    first | exact ht | exact ht.1
  have hor : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · exact Or.inl (hpos0 h)
    · exact Or.inr (by omega)
  have hne : env "c" * t ^ kn ≠ 0 := hpos.ne'
  have hL := (Real.hasDerivAt_log hne).comp t ((hasDerivAt_zpow kn t hor).const_mul (env "c"))
  have hkey : t * ((env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1)))) = kn := by
    rcases eq_or_ne t 0 with h0 | h0
    · have h1 : (t : ℝ) ^ kn ≠ 0 := fun h => hne (by rw [h, mul_zero])
      have hk0 : kn = 0 := by
        by_contra hk; rw [h0] at h1; exact h1 (zero_zpow kn hk)
      subst hk0; simp
    · have hc0 : env "c" ≠ 0 := fun h => hne (by rw [h, zero_mul])
      rw [zpow_sub_one₀ h0]
      field_simp
  obtain ⟨Q, hQ, hkQ⟩ : ∃ Q : ℝ, (env "c" * t ^ kn)⁻¹ * (env "c" * ((kn : ℝ) * t ^ (kn - 1))) = Q ∧ t * Q = kn :=
    ⟨_, rfl, hkey⟩
  rw [hQ] at hL
  have hθ := ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
  have hS := (Real.hasDerivAt_sinh _).comp t hθ
  have hC := (Real.hasDerivAt_cosh _).comp t hθ
  have hcd := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at hcd
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule6, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule6, Defined, eval, Interp.real, i2, im1, hk_n, hk_p, p1, p2, p3, p4] at hw ⊢
    have : ¬ kp - 2 < 0 := by omega
    have : ¬ kp < 2 := by omega
    have : ¬ kp ≤ 1 := by omega
    have : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
    first | tauto | simp_all
  · filter_upwards [hF] with w hw
    simp [rule6, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, hk_p, p1, p2, p3, p4] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    have : ¬ kp ≤ 1 := by omega
    have : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
    first | tauto | simp_all
  · simp only [rule6, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t (Real.hasDerivAt_cosh _ |>.comp t hθ)
    have hSq := (hasDerivAt_zpow (kp - 1) _ (Or.inr (by omega))).comp t (Real.hasDerivAt_cosh _ |>.comp t hθ)
    have hF0 := (((((hasDerivAt_id t).mul hSp).neg).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + -1)⁻¹).add
      (((((hasDerivAt_id t).const_mul (env "b" * env "d" * env "n" * env "p")).mul (Real.hasDerivAt_sinh _ |>.comp t hθ)).mul hSq).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + -1)⁻¹)).add
      (hΦ.const_mul ((env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1)) * (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + -1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rule6, eval, recEnv, Interp.real, i2, im1, hk_n, hk_p, p1, p2, p3, p4, Function.comp_def]; try (first | ring1 | simp | (left; ring1))
    · simp [rule6, eval, Interp.real, i2, im1, hk_n, hk_p, p1, p2, p3, p4, Function.comp_def]
      have hr := Real.cosh_sq_sub_sinh_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn)))
      have e1 : Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ (kp - 1) = Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ (kp - 2) * Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) := by
        rw [show kp - 1 = (kp - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
      have e2 : Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ kp = Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ (kp - 2) * Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ 2 := by
        conv_lhs => rw [show kp = (kp - 2) + 2 by ring]
        rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
      rw [show kp - 1 - 1 = kp - 2 by ring, e1, e2]
      generalize Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) ^ (kp - 2) = P
      generalize Real.sinh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = S at *
      generalize Real.cosh (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ kn))) = C at *
      rw [hkn, hkp] at hcd ⊢
      have hK : env "d" ^ 2 * env "b" ^ 2 * (kn : ℝ) ^ 2 * (kp : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      have hK' : env "b" ^ 2 * env "d" ^ 2 * (kn : ℝ) ^ 2 * (kp : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      have hK'' : (kp : ℝ) ^ 2 * env "d" ^ 2 * env "b" ^ 2 * (kn : ℝ) ^ 2 + -1 ≠ 0 := by intro h; apply hcd; linear_combination h
      field_simp
      linear_combination (-P*env "b"^2*env "d"^2*(kn:ℝ)*(kp:ℝ)*(Q*t - (kn:ℝ)*(kp:ℝ))) * hr + (-P*env "b"*env "d"*(kp:ℝ)*(-C*S + S^2*env "b"*env "d"*(kn:ℝ)*(kp:ℝ) + env "b"*env "d"*(kn:ℝ))) * hkQ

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.8 #3: closed form. -/
theorem rubi678r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" rule3.conditions
      rule3.body rule3.result := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.sinh _) ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.cosh _) ((((chain (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule3_fractional_real : rule3.HoldsF .real :=
  rubi678r3_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #4: closed form. -/
theorem rubi678r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" rule4.conditions
      rule4.body rule4.result := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.cosh _) ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.sinh _) ((((chain (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule4_fractional_real : rule4.HoldsF .real :=
  rubi678r4_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #5: lowering `p` by 2. -/
theorem rubi678r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_neg).fun_add
    (((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.cosh _) ((((chain (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow v n))))
    hd2.self_of_nhds (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W4 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rubi678r5_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

/-- 6.7.8 #6: lowering `p` by 2. -/
theorem rubi678r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      rule6.body rule6.result
      rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_neg).fun_add
    (((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow v n)))) hd2.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W4 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule6_fractional_real : rule6.HoldsF .real :=
  rubi678r6_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

/-- 6.7.8 #13: closed form. -/
theorem rubi678r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" Toolkit.rubi678r13Nondeg.conditions
      Toolkit.rubi678r13Nondeg.body Toolkit.rubi678r13Nondeg.result := by
  intro env hcs t hF
  simp [Toolkit.rubi678r13Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_add
    ((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 hp1
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real := by
  show Toolkit.rubi678r13Nondeg.HoldsF .real
  exact rubi678r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #14: closed form. -/
theorem rubi678r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" Toolkit.rubi678r14Nondeg.conditions
      Toolkit.rubi678r14Nondeg.body Toolkit.rubi678r14Nondeg.result := by
  intro env hcs t hF
  simp [Toolkit.rubi678r14Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_add
    ((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 hp1
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF .real := by
  show Toolkit.rubi678r14Nondeg.HoldsF .real
  exact rubi678r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #15: lowering `p` by 2. -/
theorem rubi678r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body rule17_nondegenerate.result
      rule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-1)) :=
    hb5.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow v n))))
    hb5.self_of_nhds (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow v n))))
    hd3.self_of_nhds (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) ^ 1 := by
    rw [K.pow_shift hb50 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) ^ 2 := by
    rw [K.pow_shift hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF .real :=
  rubi678r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

/-- 6.7.8 #16: lowering `p` by 2. -/
theorem rubi678r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule18_nondegenerate.conditions
      rule18_nondegenerate.body rule18_nondegenerate.result
      rule18_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule18_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-1)) :=
    hb5.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow v n))))
    hb5.self_of_nhds (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow v n))))
    hd3.self_of_nhds (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 1 := by
    rw [K.pow_shift hb50 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 2 := by
    rw [K.pow_shift hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF .real :=
  rubi678r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

/-- 6.7.8 #3: closed form. -/
theorem rubi678r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body rule3_nondegenerate.result := by
  intro env hcs t hF
  simp [rule3_nondegenerate, rule3, CondF, DefinedF, evalF]
    at hcs hF ⊢
  generalize env "CondF" = CondF, env "ReauthLog" = ReauthLog, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "env" = env, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.sinh _) ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.cosh _) ((((chain (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi678r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #4: closed form. -/
theorem rubi678r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" rule4_nondegenerate.conditions
      rule4_nondegenerate.body rule4_nondegenerate.result := by
  intro env hcs t hF
  simp [rule4_nondegenerate, rule4, CondF, DefinedF, evalF]
    at hcs hF ⊢
  generalize env "CondF" = CondF, env "ReauthLog" = ReauthLog, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "env" = env, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n)))
    (fc.cosh _) ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb2.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).mul_const _).fun_neg).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => d *
    (a + b * I.ln (c * P.pow v n))) (fc.sinh _) ((((chain (f := fun v => c * P.pow v n)
    (lc.ln _ hb2.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hb1.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _).const_mul _))).mul_const
    _)).congr_deriv ?_
  clear hb1 hb2 hb3
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
  rubi678r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

end

/-! Substitutions `y = c x ^ n` and `y = ln (c x ^ n)` with a factor -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule13_fractional_real : CRule.HoldsF rule13 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule14_fractional_real : CRule.HoldsF rule14 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule25_fractional_real : CRule.HoldsF rule25 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real
  (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rule26_fractional_real : CRule.HoldsF rule26 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real
  (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

end

end OSR.Rubi.S6_7_8

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S6_7_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hF
  have p1 := L.exp_ln_mul b h2
  have h4 : P.pow (c * P.pow x n) b * 2⁻¹ + -1 * 1 * (2 * P.pow (c * P.pow x n) b)⁻¹ =
      I.fn .sinh (b * I.ln (c * P.pow x n)) := by
    rw [p1.2, L.fn.sinh_exp, mul_inv]; ring
  rw [h4]
  exact ⟨⟨⟨⟨h1, p1.1⟩, ⟨h1, p1.1⟩, mul_ne_zero two_ne_zero (L.pow_ne p1.1)⟩, h3⟩, rfl⟩

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_linear LnLaws.real

theorem rule2_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hF
  have p1 := L.exp_ln_mul b h2
  have h4 : P.pow (c * P.pow x n) b * 2⁻¹ + 1 * (2 * P.pow (c * P.pow x n) b)⁻¹ =
      I.fn .cosh (b * I.ln (c * P.pow x n)) := by
    rw [p1.2, L.fn.cosh_exp, mul_inv]; ring
  rw [h4]
  exact ⟨⟨⟨⟨h1, p1.1⟩, ⟨h1, p1.1⟩, mul_ne_zero two_ne_zero (L.pow_ne p1.1)⟩, h3⟩, rfl⟩

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_linear LnLaws.real

theorem rule7_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hk, hq, hd, hb⟩ := hc
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hk0 := (L.root_of_pos _ hk).2
  have hw := L.pow.ne_zero _ _ h2
  have p1 := L.exp_ln_mul (-1 * (k : 𝕜)⁻¹) h1
  have p2 := L.exp_ln_mul (1 * (k : 𝕜)⁻¹) h1
  have h3 : -1 * I.exp (-1 * a * b * d ^ 2 * k) * P.pow x (-1 * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k) * P.pow x (1 * (k : 𝕜)⁻¹) =
        2 * b * d * k * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, mul_assoc, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.sinh_exp]
    have h4 : (b * d * k - 1) * (b * d * k + 1) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : (k : 𝕜)⁻¹ = b * d := by field_simp; linear_combination -h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h5
    · have h6 : (k : 𝕜)⁻¹ = -(b * d) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h5
  have h0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) hb) hd) hk0
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k hb rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hd rfl rfl
  have q4 := L.int_pow (e := (k : 𝕜)) k hk0 rfl rfl
  have q5 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero h0 hw) rfl rfl
  have q6 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, ← mul_zpow, ← mul_zpow, ← mul_zpow]
  refine ⟨⟨⟨⟨hk0, p1.1⟩, hk0, p2.1⟩, q5.1⟩, ⟨⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, zpow_ne_zero k h0⟩, ?_⟩
  rw [mul_zpow _ (I.fn .sinh _), one_mul, inv_mul_cancel_left₀ (zpow_ne_zero k h0)]

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_linear LnLaws.real

theorem rule8_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hk, hq, hd, hb⟩ := hc
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hk0 := (L.root_of_pos _ hk).2
  have hw := L.pow.ne_zero _ _ h2
  have p1 := L.exp_ln_mul (-1 * (k : 𝕜)⁻¹) h1
  have p2 := L.exp_ln_mul (1 * (k : 𝕜)⁻¹) h1
  have h3 : I.exp (-1 * a * b * d ^ 2 * k) * P.pow x (-1 * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k) * P.pow x (1 * (k : 𝕜)⁻¹) =
        2 * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.cosh_exp]
    have h4 : (b * d * k - 1) * (b * d * k + 1) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : (k : 𝕜)⁻¹ = b * d := by field_simp; linear_combination -h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      ring
    · have h6 : (k : 𝕜)⁻¹ = -(b * d) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      ring
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q5 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) hw) rfl rfl
  have q6 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  have h7 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [h3, q1.2, q5.2, q6.2]
  refine ⟨⟨⟨⟨hk0, p1.1⟩, hk0, p2.1⟩, q5.1⟩, ⟨q1.1, h7⟩, ?_⟩
  rw [mul_zpow, one_mul, inv_mul_cancel_left₀ h7]

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_linear LnLaws.real

theorem rule19_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hk, hq, -, -, hd, hb⟩ := hc
  obtain ⟨h00, ⟨h1, -⟩, h2⟩ := hF
  have hk0 := (L.root_of_pos _ hk).2
  have hw := L.pow.ne_zero _ _ h2
  have hm : m + 1 ≠ 0 := fun h => mul_ne_zero (mul_ne_zero hb hd) hk0
    (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hq + (m + 1) * h))
  have p1 := L.exp_ln_mul (-1 * (m + 1) * (k : 𝕜)⁻¹) h1
  have p2 := L.exp_ln_mul ((m + 1) * (k : 𝕜)⁻¹) h1
  have h3 : -1 * I.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x (-1 * (m + 1) * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x ((m + 1) * (k : 𝕜)⁻¹) =
        2 * b * d * k * (m + 1)⁻¹ * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, mul_assoc, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.sinh_exp]
    have h4 : (b * d * k - (m + 1)) * (b * d * k + (m + 1)) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : b = (m + 1) * (k : 𝕜)⁻¹ * d⁻¹ := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d
          * (a + b * I.ln x)) by
          rw [h6]; field_simp; ring,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; field_simp, L.fn.exp_neg]
      have h7 : b * d * k * (m + 1)⁻¹ = 1 := by field_simp; linear_combination h5
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h7
    · have h6 : b = -((m + 1) * (k : 𝕜)⁻¹ * d⁻¹) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d
          * (a + b * I.ln x) by
          rw [h6]; field_simp,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b
            * I.ln x)) by
          rw [h6]; field_simp; ring, L.fn.exp_neg]
      have h7 : b * d * k * (m + 1)⁻¹ = -1 := by field_simp; linear_combination h5
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h7
  have h0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) hb) hd) hk0
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k hb rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hd rfl rfl
  have q4 := L.int_pow (e := (k : 𝕜)) k hk0 rfl rfl
  have h8 : 2 * b * d * k * (m + 1)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hm)
  have q5 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero h8 hw) rfl rfl
  have q6 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  have q7 := L.int_pow (e := (k : 𝕜)) k hm rfl rfl
  rw [h3, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, ← mul_zpow, ← mul_zpow, ← mul_zpow]
  refine ⟨⟨h00, ⟨⟨hm, hk0, p1.1⟩, hm, hk0, p2.1⟩, q5.1⟩,
    ⟨q7.1, ⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, zpow_ne_zero k h0⟩, ?_⟩
  have h9 : (m + 1) ^ k ≠ 0 := zpow_ne_zero k hm
  have h10 : (2 * b * d * k) ^ k ≠ 0 := zpow_ne_zero k h0
  rw [mul_zpow _ (I.fn .sinh _), mul_zpow _ (m + 1)⁻¹, inv_zpow]
  field_simp

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_linear LnLaws.real

theorem rule20_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hk, hq, -, -, hd, hb⟩ := hc
  obtain ⟨h00, ⟨h1, -⟩, h2⟩ := hF
  have hk0 := (L.root_of_pos _ hk).2
  have hw := L.pow.ne_zero _ _ h2
  have hm : m + 1 ≠ 0 := fun h => mul_ne_zero (mul_ne_zero hb hd) hk0
    (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hq + (m + 1) * h))
  have p1 := L.exp_ln_mul (-1 * (m + 1) * (k : 𝕜)⁻¹) h1
  have p2 := L.exp_ln_mul ((m + 1) * (k : 𝕜)⁻¹) h1
  have h3 : I.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x (-1 * (m + 1) * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x ((m + 1) * (k : 𝕜)⁻¹) =
        2 * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.cosh_exp]
    have h4 : (b * d * k - (m + 1)) * (b * d * k + (m + 1)) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : b = (m + 1) * (k : 𝕜)⁻¹ * d⁻¹ := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d
          * (a + b * I.ln x)) by
          rw [h6]; field_simp; ring,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; field_simp, L.fn.exp_neg]
      ring
    · have h6 : b = -((m + 1) * (k : 𝕜)⁻¹ * d⁻¹) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d
          * (a + b * I.ln x) by
          rw [h6]; field_simp,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b
            * I.ln x)) by
          rw [h6]; field_simp; ring, L.fn.exp_neg]
      ring
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q5 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) hw) rfl rfl
  have q6 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  have h7 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [h3, q1.2, q5.2, q6.2]
  refine ⟨⟨h00, ⟨⟨hm, hk0, p1.1⟩, hm, hk0, p2.1⟩, q5.1⟩, ⟨q1.1, h7⟩, ?_⟩
  rw [mul_zpow]
  field_simp

theorem rule20_fractional_real : rule20.HoldsF .real := rule20_linear LnLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `t (c x ^ n) ^ k / (2 x ^ (n k))` is a constant for an integer `k`. -/
theorem log_weight (L : Laws I P) {c n x : 𝕜} (k : ℤ) (t : 𝕜) (h : P.powDefined x n) (hc : c ≠ 0) :
    P.powDefined (c * P.pow x n) k ∧ P.powDefined x (k * n) ∧ P.pow x (k * n) ≠ 0 ∧
      HasDerivAt (fun w => t * P.pow (c * P.pow w n) k * ((P.pow w (k * n))⁻¹ * 2⁻¹)) 0 x := by
  have h0 := L.alg.ne_zero _ _ h
  have h1 := L.alg.mul_int x n k h
  rw [mul_comm] at h1
  refine ⟨L.pow.int_defined _ k (mul_ne_zero hc h0), h1.1, L.alg.ne_zero _ _ h1.1, ?_⟩
  refine (hasDerivAt_const x (t * c ^ k * 2⁻¹)).congr_of_eventuallyEq ?_
  filter_upwards [L.pow.defined_nhds _ _ h] with w hw
  have h2 := (L.alg.mul_int w n k hw).2
  rw [mul_comm] at h2
  rw [h2, L.pow.pow_int, mul_zpow]
  have := zpow_ne_zero k (L.alg.ne_zero _ _ hw)
  field_simp

theorem rule27_nondegenerate_weight [CharZero 𝕜] (L : Laws I P) (X : PowExp I P)
    (H : ∀ u, I.lnDefined u → u ≠ 0) : AntiderivRecHoldsF I P "x" rule27_nondegenerate.conditions
        rule27_nondegenerate.body rule27_nondegenerate.result rule27_nondegenerate.integrals := by
  refine antiderivRecHoldsF_weight₂ (by decide) (by decide) (by decide)
      (by decide) fun env hc x hF => ?_
  have hb := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule27_nondegenerate, Lp52LogWeights.sinhFixed, Lp52LogWeights.fixRule,
      Lp52LogWeights.mkRule, Lp52LogWeights.body, Lp52LogWeights.result, Lp52LogWeights.ints,
      Lp52LogWeights.residual, Lp52LogWeights.coeff, Lp52LogWeights.zpowE, Lp52LogWeights.bd,
      Lp52LogWeights.signed, Lp52LogWeights.weight, Lp52LogWeights.angle, Lp52LogWeights.y,
      Lp52LogWeights.yp, Lp52LogWeights.guard, Lp52LogWeights.mul, Lp52LogWeights.add,
      Lp52LogWeights.pow, Lp52LogWeights.ln, Lp52LogWeights.exp, Lp52LogWeights.v,
      Lp52LogWeights.neg1, L.read] at hb hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hb hF ⊢
  clear hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "q" = q at *
  obtain ⟨k, hk⟩ := hb
  obtain ⟨⟨hm, hq⟩, ⟨hn, hl⟩, -⟩ := hF
  have hW := H _ hl
  have hc := left_ne_zero_of_mul hW
  have ea : d * (a + b * I.ln (c * P.pow x n)) = a * d + k * I.ln (c * P.pow x n) := by
    rw [← hk]; ring
  have e1 := X _ (k : 𝕜) hl
  have w1 := log_weight L k (I.exp (a * d)) hn hc
  have w2 := log_weight L (-k) (I.exp (-(a * d))) hn hc
  have z1 := zpow_ne_zero k hW
  push_cast at w2
  rw [hk]
  simp only [← neg_mul] at w2 ⊢
  refine ⟨⟨⟨⟨hn, w2.1⟩, w2.2.1, w2.2.2.1⟩, ⟨⟨hn, w1.1⟩, w1.2.1, w1.2.2.1⟩, ⟨w2.2.1, hm, hq⟩,
      w1.2.1, hm, hq⟩, ?_,
    by simpa using w2.2.2.2.fun_neg, w1.2.2.2⟩
  have r1 := w1.2.2.1
  have r2 := w2.2.2.1
  have e2 : P.pow (c * P.pow x n) (-(k : 𝕜)) = (P.pow (c * P.pow x n) k)⁻¹ := by
    have := L.pow.pow_int (c * P.pow x n) (-k)
    push_cast at this
    rw [this, L.pow.pow_int, zpow_neg]
  rw [ea, L.fn.sinh_exp, L.fn.exp_add, ← e1, neg_mul a d, L.fn.exp_neg, e2]
  have r3 := L.fn.exp_ne (a * d)
  rw [L.pow.pow_int]
  rw [neg_mul (k : 𝕜) n] at r2 ⊢
  field_simp
  ring

theorem rule27_nondegenerate_fractional_real : rule27_nondegenerate.HoldsF .real :=
    rule27_nondegenerate_weight Laws.real PowExp.real fun _ h => ne_of_gt h

theorem rule27_nondegenerate_fractional_complex : rule27_nondegenerate.HoldsF .complex :=
    rule27_nondegenerate_weight Laws.complex PowExp.complex fun _ h => h

theorem rule28_nondegenerate_weight [CharZero 𝕜] (L : Laws I P) (X : PowExp I P)
    (H : ∀ u, I.lnDefined u → u ≠ 0) : AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions
        rule28_nondegenerate.body rule28_nondegenerate.result rule28_nondegenerate.integrals := by
  refine antiderivRecHoldsF_weight₂ (by decide) (by decide) (by decide)
      (by decide) fun env hc x hF => ?_
  have hb := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule28_nondegenerate, Lp52LogWeights.coshFixed, Lp52LogWeights.fixRule,
      Lp52LogWeights.mkRule, Lp52LogWeights.body, Lp52LogWeights.result, Lp52LogWeights.ints,
      Lp52LogWeights.residual, Lp52LogWeights.coeff, Lp52LogWeights.zpowE, Lp52LogWeights.bd,
      Lp52LogWeights.signed, Lp52LogWeights.weight, Lp52LogWeights.angle, Lp52LogWeights.y,
      Lp52LogWeights.yp, Lp52LogWeights.guard, Lp52LogWeights.mul, Lp52LogWeights.add,
      Lp52LogWeights.pow, Lp52LogWeights.ln, Lp52LogWeights.exp, Lp52LogWeights.v,
      Lp52LogWeights.neg1, L.read] at hb hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hb hF ⊢
  clear hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "q" = q at *
  obtain ⟨k, hk⟩ := hb
  obtain ⟨⟨hm, hq⟩, ⟨hn, hl⟩, -⟩ := hF
  have hW := H _ hl
  have hc := left_ne_zero_of_mul hW
  have ea : d * (a + b * I.ln (c * P.pow x n)) = a * d + k * I.ln (c * P.pow x n) := by
    rw [← hk]; ring
  have e1 := X _ (k : 𝕜) hl
  have w1 := log_weight L k (I.exp (a * d)) hn hc
  have w2 := log_weight L (-k) (I.exp (-(a * d))) hn hc
  have z1 := zpow_ne_zero k hW
  push_cast at w2
  rw [hk]
  simp only [← neg_mul] at w2 ⊢
  refine ⟨⟨⟨⟨hn, w2.1⟩, w2.2.1, w2.2.2.1⟩, ⟨⟨hn, w1.1⟩, w1.2.1, w1.2.2.1⟩, ⟨w2.2.1, hm, hq⟩,
      w1.2.1, hm, hq⟩, ?_,
    w2.2.2.2, w1.2.2.2⟩
  have r1 := w1.2.2.1
  have r2 := w2.2.2.1
  have e2 : P.pow (c * P.pow x n) (-(k : 𝕜)) = (P.pow (c * P.pow x n) k)⁻¹ := by
    have := L.pow.pow_int (c * P.pow x n) (-k)
    push_cast at this
    rw [this, L.pow.pow_int, zpow_neg]
  rw [ea, L.fn.cosh_exp, L.fn.exp_add, ← e1, neg_mul a d, L.fn.exp_neg, e2]
  have r3 := L.fn.exp_ne (a * d)
  rw [L.pow.pow_int]
  rw [neg_mul (k : 𝕜) n] at r2 ⊢
  field_simp
  ring

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real :=
    rule28_nondegenerate_weight Laws.real PowExp.real fun _ h => ne_of_gt h

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF .complex :=
    rule28_nondegenerate_weight Laws.complex PowExp.complex fun _ h => h

end

end OSR.Rubi.S6_7_8
