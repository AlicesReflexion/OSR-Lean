module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_1_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.InverseTrigonometric
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseSine
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_6

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

def zeroA (key : String) : ℝ := if key="n" ∨ key="p" then 1 else 0

/-- `S5_1_6.rule29_nondegenerate`, stated through its shared definition. -/
def rule29_nondegenerate : CRule := Toolkit.rubi516r29Nondeg

/-- counterexample: The source admits a = 0 while the residual is undefined. Add a ≠ 0. -/
theorem rule29_nondegenerate_counterexample_real : ¬ rule29_nondegenerate.Holds .real := by
  show ¬ Toolkit.rubi516r29Nondeg.Holds .real
  show ¬ AntiderivSubstHolds Interp.real "x" Toolkit.rubi516r29Nondeg.conditions Toolkit.rubi516r29Nondeg.body Toolkit.rubi516r29Nondeg.result Toolkit.rubi516r29Nondeg.integrals Toolkit.rubi516r29Nondeg.substs
  apply not_antiderivSubstHolds_integrand zeroA (1:ℝ)
  · norm_num [Toolkit.rubi516r29Nondeg, zeroA, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1:ℝ)≠0)] with w hw
    norm_num [Toolkit.rubi516r29Nondeg, zeroA, Defined, eval, Interp.real, hw]
  · refine ⟨_,List.mem_cons_self,?_⟩
    norm_num [Toolkit.rubi516r29Nondeg, zeroA, substAt, Defined, eval, Interp.real, Real.cos_pi_div_two]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

/-- Preserve the original transform; exclude the constant argument that maps to a pole of tan. -/
def rule29_nondegenerate_proposal : CRule := { Toolkit.rubi516r29Nondeg with
  conditions := .ne (.var "a") (.int 0) :: Toolkit.rubi516r29Nondeg.conditions }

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

end OSR.Rubi.S5_1_6
