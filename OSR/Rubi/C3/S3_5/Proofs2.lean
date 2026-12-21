module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.CalculusLogCut
public import OSR.Handoff.Lp37LogBoundary
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C3.S3.Lemmas
public import OSR.Rubi.C3.S3_5.Lemmas
public import OSR.Rubi.C3.S3_5.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec14
public import OSR.Toolkit.IntegrationRec25
public import OSR.Toolkit.IntegrationRec7
public import OSR.Toolkit.LocalSimp.Lp37LogSetB
public import OSR.Toolkit.LocalSimp.Lp38Algebra
public import OSR.Toolkit.LocalSimp.Lp38MiscLog
public import OSR.Toolkit.Lp49LogSwap
public import OSR.Toolkit.Lp49LogSwapBoundary
public import OSR.Toolkit.Lp60Cx7
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.Lp49LogSwap

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_5

section
attribute [local simp] _root_.OSR.Toolkit.lp37LogSetB_readP2 _root_.OSR.Toolkit.lp37LogSetB_readP1 _root_.OSR.Toolkit.lp37LogSetB_readP0 _root_.OSR.Toolkit.lp37LogSetB_readM2 _root_.OSR.Toolkit.lp37LogSetB_readM1
open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary

def s5 (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="d" ∨ s="e" ∨ s="n" ∨ s="q" then 1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_3_5_r21 with NeQ[Multiply[b, n, q, Add[p, 1]], 0]; NeQ[Multiply[b, n, q], 0] (numerically checked) -/
def rule28_nondegenerate : CRule where
  id := "integration.rubi_3_5_r21_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int 0)]
  priority := 9020
  description := "rubi_3_5_r21 with NeQ[Multiply[b, n, q, Add[p, 1]], 0]; NeQ[Multiply[b, n, q], 0] (numerically checked)"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:21" "3 Logarithms/3.5 Miscellaneous logarithms.m#21"

end

section
attribute [local simp] _root_.OSR.Toolkit.lp37LogSetB_readP2 _root_.OSR.Toolkit.lp37LogSetB_readP1 _root_.OSR.Toolkit.lp37LogSetB_readP0 _root_.OSR.Toolkit.lp37LogSetB_readM2 _root_.OSR.Toolkit.lp37LogSetB_readM1
open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rule28_nondegenerate_counterexample_complex : ¬ rule28_nondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rule28_nondegenerate.conditions, g.Holds Interp.complex s5 := by
    norm_num [rule28_nondegenerate, s5, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s5 "x" w) rule28_nondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rule28_nondegenerate, s5, Defined, eval, Interp.complex, hw]
  apply badRec rule28_nondegenerate rfl s5 _ cs dom
  · intro k hc
    norm_num [rule28_nondegenerate, s5,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.2 + (p.1 + 1) * k "I1"
    have eq := equal_cut_values P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [rule28_nondegenerate] at hi
    subst i
    rfl

def s6 (s : String) : ℂ := if s="a" ∨ s="c" ∨ s="n" ∨ s="e" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi_3_5_r23 with NeQ[a, 0]; NeQ[n, 0] -/
def rule30_nondegenerate : CRule where
  id := "integration.rubi_3_5_r23_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "n"))) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "n", "q"]
  conditions := [.eq (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "q"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9153
  description := "rubi_3_5_r23 with NeQ[a, 0]; NeQ[n, 0]"
  provenance := S3.Helpers.integrationRec97_migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:23" "3 Logarithms/3.5 Miscellaneous logarithms.m#23"

end

section
attribute [local simp] _root_.OSR.Toolkit.lp37LogSetB_readP2 _root_.OSR.Toolkit.lp37LogSetB_readP1 _root_.OSR.Toolkit.lp37LogSetB_readP0 _root_.OSR.Toolkit.lp37LogSetB_readM2 _root_.OSR.Toolkit.lp37LogSetB_readM1
open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rule30_nondegenerate_counterexample_complex : ¬ rule30_nondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rule30_nondegenerate.conditions, g.Holds Interp.complex s6 := by
    norm_num [rule30_nondegenerate, s6, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s6 "x" w) rule30_nondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rule30_nondegenerate, s6, Defined, eval, Interp.complex, hw]
  apply badRec rule30_nondegenerate rfl s6 _ cs dom
  · intro k hc
    norm_num [rule30_nondegenerate, s6,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := -(p.2 * p.1⁻¹) + (p.1 + 1) * k "I1"
    have eq := equal_cut_values_at P (by dsimp [P]; fun_prop (disch := norm_num)) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [rule30_nondegenerate] at hi
    subst i
    rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.lp38Algebra_readNext _root_.OSR.Toolkit.lp38Algebra_readCast
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

def guard2 : Cond := .eq (.var "e") (.int 0)

def rule30_nondegenerateConstantLogTerm : CRule := { rule30_nondegenerate with
  id := rule30_nondegenerate.id ++ "_constant_log_term"
  conditions := rule30_nondegenerate.conditions ++ [guard2] }

theorem rule30_nondegenerateConstantLogTerm_complex : rule30_nondegenerateConstantLogTerm.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule30_nondegenerateConstantLogTerm.conditions rule30_nondegenerate.body rule30_nondegenerate.result rule30_nondegenerate.integrals
  intro env guards t source
  have hc (g : Cond) (hg : g ∈ rule30_nondegenerate.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards guard2 (by simp [rule30_nondegenerateConstantLogTerm])
  simp [guard2,Cond.Holds,Defined,eval,Interp.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update env "x" z) rule30_nondegenerate.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have heq := hc (.eq (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "q"))) (.int 0)) (by normalise [rule30_nondegenerate])
  normalise [Cond.Holds, Defined, eval] at heq
  have hN0 := hc (.ne (.var "a") (.int 0)) (by normalise [rule30_nondegenerate])
  normalise [Cond.Holds, Defined, eval, Interp.complex, h2] at hN0
  have hN1 := hc (.ne (.var "n") (.int 0)) (by normalise [rule30_nondegenerate])
  normalise [Cond.Holds, Defined, eval, Interp.complex, h2] at hN1
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [rule30_nondegenerate, Defined, eval, Interp.complex, hm1, hk_n] at h
  have h_n : env "n" = (i : ℂ) := (intValue?_eq _ _).1 hk_n
  rcases hk_q : intValue? (env "q") with _ | s
  · exfalso
    have h := hF.self_of_nhds
    normalise [rule30_nondegenerate, Defined, eval, Interp.complex, hm1, hk_n, hk_q] at h
  have h_q : env "q" = (s : ℂ) := (intValue?_eq _ _).1 hk_q
  have hi0 : i ≠ 0 := by intro h; apply hN1; rw [h_n, h]; simp
  have hw0 : ∀ w : ℂ, env "c" * w ^ i ≠ 0 → w ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact h rfl
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule30_nondegenerate.body →
      env "c" * w ^ i ≠ 0 ∧ (s < 0 → ¬Complex.log (env "c" * w ^ i) = 0) ∧ ¬(env "a" * w + env "b" * Complex.log (env "c" * w ^ i) ^ s) = 0 := by
    intro w h
    normalise [rule30_nondegenerate, Defined, eval, Interp.complex, hk_n, hk_q, hm1, h2] at h
    grind
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [Defined, eval, Interp.complex, hk_n, hk_q, hm1]
    exact ⟨⟨⟨fun _ => hw0 w h1, mul_ne_zero_iff.mp h1⟩, h2'⟩, hw0 w h1, h3⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [rule30_nondegenerate, Defined, eval, Interp.complex, recEnv, hk_n, hk_q, hm1, hN0]
    exact ⟨⟨fun _ => hw0 w h1, mul_ne_zero_iff.mp h1⟩, ⟨⟨fun _ => hw0 w h1, mul_ne_zero_iff.mp h1⟩, h2'⟩, h3⟩
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hpos, hL0', hU0⟩ := hD t hF.self_of_nhds
    have hd : env "d"=0 := by simpa [extra] using heq
    simpa [rule30_nondegenerate,eval,recEnv,Interp.complex,hd,extra,hk_q,hk_n,h2,hm1] using (hasDerivAt_const t (0:ℂ))

def guard3 : Cond := .eq (.var "e") (.int 0)

def rule28_nondegenerateConstantLogTerm : CRule := { rule28_nondegenerate with
  id := rule28_nondegenerate.id ++ "_constant_log_term"
  conditions := rule28_nondegenerate.conditions ++ [guard3] }

theorem rule28_nondegenerateConstantLogTerm_complex : rule28_nondegenerateConstantLogTerm.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule28_nondegenerateConstantLogTerm.conditions rule28_nondegenerate.body rule28_nondegenerate.result rule28_nondegenerate.integrals
  intro env guards t source
  have hc (g : Cond) (hg : g ∈ rule28_nondegenerate.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards guard3 (by simp [rule28_nondegenerateConstantLogTerm])
  simp [guard3,Cond.Holds,Defined,eval,Interp.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update env "x" z) rule28_nondegenerate.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hW1 : (env "b" * env "n" * env "q" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by normalise [rule28_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : (env "b" * env "n" * env "q") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int 0)) (by normalise [rule28_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrq : env "r" = env "q" + -1 * 1 := by
    have h := hc (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by normalise [rule28_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    normalise [rule28_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkp : intValue? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [rule28_nondegenerate, Defined, eval, Interp.complex, hkm, hkp] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    normalise [rule28_nondegenerate, Defined, eval, Interp.complex, hkm, hkp, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    normalise [rule28_nondegenerate, Defined, eval, Interp.complex, hkm, hkp, hkq, hkn] at h
  rcases hkr : intValue? (env "r") with _ | rr
  · exfalso
    have h := hF.self_of_nhds
    normalise [rule28_nondegenerate, Defined, eval, Interp.complex, hkm, hkp, hkq, hkn, hkr] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq _ _).1 hkm
  have h_p : env "p" = (i : ℂ) := (intValue?_eq _ _).1 hkp
  have h_q : env "q" = (l : ℂ) := (intValue?_eq _ _).1 hkq
  have h_n : env "n" = (j : ℂ) := (intValue?_eq _ _).1 hkn
  have h_r : env "r" = (rr : ℂ) := (intValue?_eq _ _).1 hkr
  have hrr : rr = l - 1 := by
    have : (rr : ℂ) = (l : ℂ) - 1 := by rw [← h_r, ← h_q, hrq]; ring
    exact_mod_cast this
  subst hrr
  have e1 : intValue? (env "p" + 1) = some (i + 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : intValue? (env "m" + -1 * 1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : intValue? (env "m" + -1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule28_nondegenerate.body →
      w ≠ 0 ∧ env "c" * w ^ j ≠ 0 ∧ (l < 1 → Complex.log (env "c" * w ^ j) ≠ 0) ∧ (i < 0 → (env "a" * w ^ k + env "b" * Complex.log (env "c" * w ^ j) ^ l) ≠ 0) := by
    intro w h
    normalise [rule28_nondegenerate, Defined, eval, Interp.complex, hkm, hkp, hkq, hkn, hkr, hm1] at h
    grind
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi'
    subst hi'
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    normalise [Defined, eval, Interp.complex, hkm, hkq, hkn, e2, e2', h1, h2]
    exact ⟨fun h => h3 (by omega), i, hkp, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    normalise [rule28_nondegenerate, Defined, eval, Interp.complex, recEnv, hkm, hkq, hkn, e1, hm1, h1, h2]
    exact ⟨⟨⟨fun h => h3 (by omega), fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hc0, hL1, hS0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (k - 1) * (env "a" * t ^ k + env "b" * Complex.log (env "c" * t ^ j) ^ l) ^ i) t := by
      convert hΦ using 1
      normalise [eval, Interp.complex, hkm, hkq, hkn, hkp, e2, e2']
    have coef : env "b"*env "d"*env "n"*env "q" * ((env "q")⁻¹*((env "n")⁻¹*(env "b")⁻¹))=env "d" := by
      field_simp [hW2'.1.1,hW2'.1.2,hW2'.2]
    have powstep : t^k*t⁻¹=t^(k-1) := by rw [sub_eq_add_neg, zpow_add₀ ht0]; simp
    have deriv := hΦ'.const_mul (env "d")
    convert deriv using 1
    · funext w
      normalise [rule28_nondegenerate,eval,Interp.complex,recEnv,extra,hm1,coef]
    · normalise [rule28_nondegenerate,eval,Interp.complex,extra,hkm,hkn,hkq,hkp,hkr,hm1]
      linear_combination env "d" * (env "a"*t^k+env "b"*Complex.log (env "c"*t^j)^l)^i * powstep

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

def rule27_nondegenerate : CRule where
  id := "integration.rubi_3_5_r20_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "n", "p", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 3870
  description := "RUBI 3.5 #20"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:20" "3 Logarithms/3.5 Miscellaneous logarithms.m#20"

end

section
attribute [local simp] _root_.OSR.Toolkit.lp38MiscLog_readZero _root_.OSR.Toolkit.lp38MiscLog_readNegOne _root_.OSR.Toolkit.readCastNext _root_.OSR.Toolkit.lp38MiscLog_readCast
open OSR OSR.Calculus Filter Topology
open OSR.IntegrationNum1
open IntegrationNum1

/-- The nonzero denominator in the parent implies that e=0 also forces d=0. -/
def rule27_nondegenerateZeroScale : CRule := { rule27_nondegenerate with
  id := rule27_nondegenerate.id ++ "_zero_scale"
  conditions := rule27_nondegenerate.conditions ++ [.eq (.var "e") (.int 0)] }

theorem rule27_nondegenerateZeroScale_complex : rule27_nondegenerateZeroScale.Holds .complex := by
  intro env guards t source
  have he := guards (.eq (.var "e") (.int 0)) (by simp [rule27_nondegenerateZeroScale])
  have hg := guards _ (show rule27_nondegenerate.conditions[3]! ∈ rule27_nondegenerateZeroScale.conditions by
    simp [rule27_nondegenerateZeroScale,rule27_nondegenerate])
  have hrel := guards _ (show rule27_nondegenerate.conditions[2]! ∈ rule27_nondegenerateZeroScale.conditions by
    simp [rule27_nondegenerateZeroScale,rule27_nondegenerate])
  norm_num [rule27_nondegenerate,Cond.Holds,Defined,eval,Interp.complex] at he hg hrel
  have hd : env "d" = 0 := by simp [he,hg.1.1.1,hg.1.1.2,hg.1.2] at hrel; tauto
  constructor
  · filter_upwards [source] with z hz
    rcases hp : intValue? (env "p") with _ | k
    · simp [rule27_nondegenerateZeroScale,rule27_nondegenerate,Defined,eval,Interp.complex,hp] at hz
    have hu := readNext hp
    simp [rule27_nondegenerateZeroScale,rule27_nondegenerate,Defined,eval,Interp.complex,hp,hu] at hz ⊢
    grind
  · simpa [rule27_nondegenerateZeroScale,rule27_nondegenerate,eval,Interp.complex,he,hd] using
      (hasDerivAt_const t (0:ℂ))

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem swap_step (I : Interp K) (nonzero : ∀ x, I.lnDefined x → x≠0)
    (law : ∀ f u a (n m : ℤ), I.lnDefined f → I.lnDefined u →
      a*I.ln u=n → a*I.ln f=m → f^n=u^m) :
    WeightedStep I Toolkit.lp49LogSwap_repaired.conditions Toolkit.lp49LogSwap_repaired.body Toolkit.lp49LogSwap_repaired.integrals[0].2 (.int 1) := by
  intro env guards x u src
  have guard := guards (.int (Toolkit.Statements.expo "f")) (by simp [Toolkit.lp49LogSwap_repaired])
  simp [Cond.Holds,Defined,eval] at guard
  rcases hm : I.toInt? (env "a"*I.ln (env "f")) with _|m
  · simp [hm] at guard
  rcases hn : I.toInt? (env "a"*I.ln u) with _|n
  · simp [Toolkit.lp49LogSwap_repaired,rule41,Defined,eval,weightedEnv,hn] at src
  simp [Toolkit.lp49LogSwap_repaired,rule41,Defined,eval,weightedEnv,hn] at src
  have eq := law (env "f") u (env "a") n m guard.1 src.1 ((I.toInt?_eq ..).1 hn) ((I.toInt?_eq ..).1 hm)
  simpa [Toolkit.lp49LogSwap_repaired,rule41,Defined,eval,weightedEnv,hm,hn,guard.1,nonzero _ src.1] using eq

theorem complex_law (f u a : ℂ) (n m : ℤ) (hf : f≠0) (hu : u≠0)
    (hn : a*Complex.log u=n) (hm : a*Complex.log f=m) : f^n=u^m := by
  simpa [hn,hm] using Toolkit.lp49LogSwap_native f u a hf hu

/-- `S3_5.rule41_nondegenerate`, stated through its shared definition. -/
def rule41_nondegenerate : CRule := Toolkit.lp49LogSwap_repaired

theorem rule41_nondegenerate_complex : rule41_nondegenerate.Holds .complex := by
  show Toolkit.lp49LogSwap_repaired.Holds .complex
  exact single
    (swap_step .complex (fun _ h => h) complex_law)

theorem rule41_nondegenerate_real : rule41_nondegenerate.Holds .real := by
  show Toolkit.lp49LogSwap_repaired.Holds .real
  exact single (swap_step .real (fun _ h => h.ne') (by
  intro f u a n m hf hu hn hm
  change 0<f at hf
  change 0<u at hu
  change a*Real.log u=n at hn
  change a*Real.log f=m at hm
  apply Complex.ofReal_injective
  push_cast
  apply complex_law (f:ℂ) (u:ℂ) (a:ℂ) n m (by exact_mod_cast hf.ne') (by exact_mod_cast hu.ne')
  · rw [← Complex.ofReal_log hu.le];exact_mod_cast hn
  · rw [← Complex.ofReal_log hf.le];exact_mod_cast hm))

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem fails (I : Interp K) (F : K) (h1 : I.lnDefined 1 ∧ I.ln 1=0)
    (logF : I.ln F=1/2) : ¬ AntiderivRecHolds I "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  intro valid
  have zero := I.toInt?_cast 0
  have dom : ∀ᶠ z in 𝓝 (0:K), Defined I (Function.update (Toolkit.lp49LogSwapBoundary_sample F) "x" z) rule41.body := by
    filter_upwards with z
    simpa [rule41,Toolkit.lp49LogSwapBoundary_sample,Defined,eval,h1.1,h1.2] using
      (show ∃ n : ℤ, I.toInt? (0:K)=some n ∧ (n<0 → F≠0) from ⟨0,by simpa using zero,by omega⟩)
  have res := (valid (Toolkit.lp49LogSwapBoundary_sample F) (by simp [rule41]) 0 dom).1 ("I1",Toolkit.Statements.power "u" "f") (by simp [rule41])
  obtain ⟨_,n,hn⟩ := Toolkit.lp49LogSwap_necessary I (Toolkit.lp49LogSwapBoundary_sample F) 0 res.self_of_nhds
  have eq := (I.toInt?_eq ..).1 hn
  simp [eval,Toolkit.lp49LogSwapBoundary_sample,logF] at eq
  have doubled : (1:K)=((2*n:ℤ):K) := by push_cast;linear_combination 2*eq
  have bad : (1:ℤ)=2*n := by exact_mod_cast doubled
  omega

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule41_counterexample_real : ¬ rule41.Holds .real := fails .real (Real.exp (1/2))
  (by norm_num [Interp.real]) (by simp [Interp.real])

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule41_counterexample_complex : ¬ rule41.Holds .complex := fails .complex ((Real.exp (1/2):ℝ):ℂ)
  (by norm_num [Interp.complex]) (by
    change Complex.log ((Real.exp (1/2):ℝ):ℂ)=1/2
    rw [← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    norm_num)

theorem active (I : Interp K) (h1 : I.lnDefined 1 ∧ I.ln 1=0) :
    ∃ env : String → K, (∀ c∈Toolkit.lp49LogSwap_repaired.conditions,c.Holds I env) ∧
      (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) Toolkit.lp49LogSwap_repaired.body) ∧
      eval I env Toolkit.lp49LogSwap_repaired.body=1 := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  refine ⟨fun _ => 1,?_,?_,?_⟩
  · simp [Toolkit.lp49LogSwap_repaired,rule41,Cond.Holds,Defined,eval,h1.1,h1.2,zero]
  · filter_upwards with z
    simp [Toolkit.lp49LogSwap_repaired,rule41,Defined,eval,h1.1,h1.2,zero]
  · simp [Toolkit.lp49LogSwap_repaired,rule41,eval,h1.2,zero]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with c = 1, q = 2, r = 1, u = -2 (other metavariables 0) the conditions hold and the integrand is defined near x = 0.0, but a residual integrand is not defined at x = 0.0 (Lean theorem OSR.Lp53RefR8.r71_counterexample_real). -/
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
  refine not_antiderivRecHolds_integrand (fun s => if s = "c" then (1 : ℝ) else if s = "q" then (2 : ℝ) else if s = "r" then (1 : ℝ) else if s = "u" then (-2 : ℝ) else 0) (0 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule45, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (0 : ℝ) - 1/16 < 0 by norm_num) (show (0 : ℝ) < 0 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule45, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule45, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule45, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and a residual integrand is undefined there (Lean theorem OSR.Lp60Cx7.r71_counterexample_complex). -/
theorem rule45_counterexample_complex : ¬ rule45.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule45.conditions rule45.body rule45.result rule45.integrals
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
  refine not_antiderivRecHolds_integrand (fun s => if s = "c" then (1 : ℂ) else if s = "q" then (2 : ℂ) else if s = "r" then (1 : ℂ) else if s = "u" then (-2 : ℂ) else 0) (0 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "c" then (1 : ℂ) else if s = "q" then (2 : ℂ) else if s = "r" then (1 : ℂ) else if s = "u" then (-2 : ℂ) else 0) (0 : ℂ) rule45.body (by simp [rule45, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx7_cx_sqrt_eq_zero, Toolkit.lp60Cx7_cx_sqrt_one, Toolkit.lp60Cx7_cx_sqrt_2, Toolkit.lp60Cx7_cx_sqrt_inv_2, Toolkit.lp60Cx7_cx_sqrt_3, Toolkit.lp60Cx7_cx_sqrt_inv_3, Toolkit.lp60Cx7_cx_sqrt_4, Toolkit.lp60Cx7_cx_sqrt_inv_4, Toolkit.lp60Cx7_cx_sqrt_5, Toolkit.lp60Cx7_cx_sqrt_inv_5, Toolkit.lp60Cx7_cx_sqrt_6, Toolkit.lp60Cx7_cx_sqrt_inv_6, Toolkit.lp60Cx7_cx_sqrt_7, Toolkit.lp60Cx7_cx_sqrt_inv_7, Toolkit.lp60Cx7_cx_sqrt_8, Toolkit.lp60Cx7_cx_sqrt_inv_8, Toolkit.lp60Cx7_cx_sqrt_9, Toolkit.lp60Cx7_cx_sqrt_inv_9, Toolkit.lp60Cx7_cx_sqrt_10, Toolkit.lp60Cx7_cx_sqrt_inv_10, Toolkit.lp60Cx7_cx_sqrt_11, Toolkit.lp60Cx7_cx_sqrt_inv_11, Toolkit.lp60Cx7_cx_sqrt_12, Toolkit.lp60Cx7_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx7_cx_sqrt_eq_zero, Toolkit.lp60Cx7_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx7_cx_sqrt_2, Toolkit.lp60Cx7_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx7_cx_sqrt_3, Toolkit.lp60Cx7_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx7_cx_sqrt_4, Toolkit.lp60Cx7_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx7_cx_sqrt_5, Toolkit.lp60Cx7_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx7_cx_sqrt_6, Toolkit.lp60Cx7_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx7_cx_sqrt_7, Toolkit.lp60Cx7_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx7_cx_sqrt_8, Toolkit.lp60Cx7_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx7_cx_sqrt_9, Toolkit.lp60Cx7_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx7_cx_sqrt_10, Toolkit.lp60Cx7_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx7_cx_sqrt_11, Toolkit.lp60Cx7_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx7_cx_sqrt_12, Toolkit.lp60Cx7_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule45, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx7_cx_sqrt_eq_zero, Toolkit.lp60Cx7_cx_sqrt_one, Toolkit.lp60Cx7_cx_sqrt_2, Toolkit.lp60Cx7_cx_sqrt_inv_2, Toolkit.lp60Cx7_cx_sqrt_3, Toolkit.lp60Cx7_cx_sqrt_inv_3, Toolkit.lp60Cx7_cx_sqrt_4, Toolkit.lp60Cx7_cx_sqrt_inv_4, Toolkit.lp60Cx7_cx_sqrt_5, Toolkit.lp60Cx7_cx_sqrt_inv_5, Toolkit.lp60Cx7_cx_sqrt_6, Toolkit.lp60Cx7_cx_sqrt_inv_6, Toolkit.lp60Cx7_cx_sqrt_7, Toolkit.lp60Cx7_cx_sqrt_inv_7, Toolkit.lp60Cx7_cx_sqrt_8, Toolkit.lp60Cx7_cx_sqrt_inv_8, Toolkit.lp60Cx7_cx_sqrt_9, Toolkit.lp60Cx7_cx_sqrt_inv_9, Toolkit.lp60Cx7_cx_sqrt_10, Toolkit.lp60Cx7_cx_sqrt_inv_10, Toolkit.lp60Cx7_cx_sqrt_11, Toolkit.lp60Cx7_cx_sqrt_inv_11, Toolkit.lp60Cx7_cx_sqrt_12, Toolkit.lp60Cx7_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx7_cx_sqrt_eq_zero, Toolkit.lp60Cx7_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx7_cx_sqrt_2, Toolkit.lp60Cx7_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx7_cx_sqrt_3, Toolkit.lp60Cx7_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx7_cx_sqrt_4, Toolkit.lp60Cx7_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx7_cx_sqrt_5, Toolkit.lp60Cx7_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx7_cx_sqrt_6, Toolkit.lp60Cx7_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx7_cx_sqrt_7, Toolkit.lp60Cx7_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx7_cx_sqrt_8, Toolkit.lp60Cx7_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx7_cx_sqrt_9, Toolkit.lp60Cx7_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx7_cx_sqrt_10, Toolkit.lp60Cx7_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx7_cx_sqrt_11, Toolkit.lp60Cx7_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx7_cx_sqrt_12, Toolkit.lp60Cx7_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule45, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx7_cx_sqrt_eq_zero, Toolkit.lp60Cx7_cx_sqrt_one, Toolkit.lp60Cx7_cx_sqrt_2, Toolkit.lp60Cx7_cx_sqrt_inv_2, Toolkit.lp60Cx7_cx_sqrt_3, Toolkit.lp60Cx7_cx_sqrt_inv_3, Toolkit.lp60Cx7_cx_sqrt_4, Toolkit.lp60Cx7_cx_sqrt_inv_4, Toolkit.lp60Cx7_cx_sqrt_5, Toolkit.lp60Cx7_cx_sqrt_inv_5, Toolkit.lp60Cx7_cx_sqrt_6, Toolkit.lp60Cx7_cx_sqrt_inv_6, Toolkit.lp60Cx7_cx_sqrt_7, Toolkit.lp60Cx7_cx_sqrt_inv_7, Toolkit.lp60Cx7_cx_sqrt_8, Toolkit.lp60Cx7_cx_sqrt_inv_8, Toolkit.lp60Cx7_cx_sqrt_9, Toolkit.lp60Cx7_cx_sqrt_inv_9, Toolkit.lp60Cx7_cx_sqrt_10, Toolkit.lp60Cx7_cx_sqrt_inv_10, Toolkit.lp60Cx7_cx_sqrt_11, Toolkit.lp60Cx7_cx_sqrt_inv_11, Toolkit.lp60Cx7_cx_sqrt_12, Toolkit.lp60Cx7_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx7_cx_sqrt_eq_zero, Toolkit.lp60Cx7_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx7_cx_sqrt_2, Toolkit.lp60Cx7_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx7_cx_sqrt_3, Toolkit.lp60Cx7_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx7_cx_sqrt_4, Toolkit.lp60Cx7_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx7_cx_sqrt_5, Toolkit.lp60Cx7_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx7_cx_sqrt_6, Toolkit.lp60Cx7_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx7_cx_sqrt_7, Toolkit.lp60Cx7_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx7_cx_sqrt_8, Toolkit.lp60Cx7_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx7_cx_sqrt_9, Toolkit.lp60Cx7_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx7_cx_sqrt_10, Toolkit.lp60Cx7_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx7_cx_sqrt_11, Toolkit.lp60Cx7_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx7_cx_sqrt_12, Toolkit.lp60Cx7_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp [rule45, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx7_cx_sqrt_eq_zero, Toolkit.lp60Cx7_cx_sqrt_one, Toolkit.lp60Cx7_cx_sqrt_2, Toolkit.lp60Cx7_cx_sqrt_inv_2, Toolkit.lp60Cx7_cx_sqrt_3, Toolkit.lp60Cx7_cx_sqrt_inv_3, Toolkit.lp60Cx7_cx_sqrt_4, Toolkit.lp60Cx7_cx_sqrt_inv_4, Toolkit.lp60Cx7_cx_sqrt_5, Toolkit.lp60Cx7_cx_sqrt_inv_5, Toolkit.lp60Cx7_cx_sqrt_6, Toolkit.lp60Cx7_cx_sqrt_inv_6, Toolkit.lp60Cx7_cx_sqrt_7, Toolkit.lp60Cx7_cx_sqrt_inv_7, Toolkit.lp60Cx7_cx_sqrt_8, Toolkit.lp60Cx7_cx_sqrt_inv_8, Toolkit.lp60Cx7_cx_sqrt_9, Toolkit.lp60Cx7_cx_sqrt_inv_9, Toolkit.lp60Cx7_cx_sqrt_10, Toolkit.lp60Cx7_cx_sqrt_inv_10, Toolkit.lp60Cx7_cx_sqrt_11, Toolkit.lp60Cx7_cx_sqrt_inv_11, Toolkit.lp60Cx7_cx_sqrt_12, Toolkit.lp60Cx7_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx7_cx_sqrt_eq_zero, Toolkit.lp60Cx7_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx7_cx_sqrt_2, Toolkit.lp60Cx7_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx7_cx_sqrt_3, Toolkit.lp60Cx7_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx7_cx_sqrt_4, Toolkit.lp60Cx7_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx7_cx_sqrt_5, Toolkit.lp60Cx7_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx7_cx_sqrt_6, Toolkit.lp60Cx7_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx7_cx_sqrt_7, Toolkit.lp60Cx7_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx7_cx_sqrt_8, Toolkit.lp60Cx7_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx7_cx_sqrt_9, Toolkit.lp60Cx7_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx7_cx_sqrt_10, Toolkit.lp60Cx7_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx7_cx_sqrt_11, Toolkit.lp60Cx7_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx7_cx_sqrt_12, Toolkit.lp60Cx7_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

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
theorem rule27_nondegenerate_real : rule27_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule27_nondegenerate.conditions rule27_nondegenerate.body rule27_nondegenerate.result
  refine antideriv_open Calc.real _ _ ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule27_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule27_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rule27_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  rcases hq : Interp.real.toInt? (env "q") with _ | q
  · have h := hF.self_of_nhds
    trigSimp [rule27_nondegenerate, Defined, eval, hq] at h
  have eq := (Interp.real.toInt?_eq _ _).mp hq
  rcases hr : Interp.real.toInt? (env "r") with _ | r
  · have h := hF.self_of_nhds
    trigSimp [rule27_nondegenerate, Defined, eval, hr] at h
  have er := (Interp.real.toInt?_eq _ _).mp hr
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : Interp.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : Interp.real.toInt? ((env "q" + (-1))) = some (q - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [eq]; castExponent)
  have u4 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule27_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g0
  have hrq : r = q - 1 := by
    have hr : (r:ℝ) = q-1 := by rw [← er, ← eq]; linarith
    exact_mod_cast hr
  have g1 := hc (.ne (.var "p") (.int (-1))) (by simp [rule27_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g1
  have g2 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0)) (by simp [rule27_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g2
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule27_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g3
  have hd := hF.self_of_nhds
  trigSimp [rule27_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at hd
  have hlog : 0 < ((env "c" * ((t) ^ (n)))) := by
    change Interp.real.lnDefined _; clear * - hd; tauto
  have hnzlog : ((env "c" * ((t) ^ (n)))) ≠ 0 := ne_of_gt hlog
  have hoklog : Calc.real.lnOk ((env "c" * ((t) ^ (n)))) := hlog
  have logLeft := (mul_ne_zero_iff.mp hnzlog).1
  have logRight := (mul_ne_zero_iff.mp hnzlog).2
  have ht : t ≠ 0 := by clear * - hd; tauto
  have src0 : m<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → (t)≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : (t)≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have src3 : p<0 → (((env "a" * ((t) ^ (m))) + (env "b" * ((Interp.real.ln ((env "c" * ((t) ^ (n))))) ^ (q))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd3S5 : (p + 1)<0 → (((env "a" * ((t) ^ (m))) + (env "b" * ((Interp.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))≠0 := by
    intro h
    negativeDomain src3
  have od3S5 : (((env "a" * ((t) ^ (m))) + (env "b" * ((Interp.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd3S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd3S5 od3S5
  have src4 : q<0 → (Interp.real.ln ((env "c" * ((t) ^ (n))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd4S4 : q<0 → (Interp.real.ln ((env "c" * ((t) ^ (n)))))≠0 := by
    intro h
    negativeDomain src4
  have od4S4 : (Interp.real.ln ((env "c" * ((t) ^ (n)))))≠0 ∨ 0 ≤ q := by by_cases h : q<0; exact Or.inl (nd4S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd4S4 od4S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule27_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rule27_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigSimp [rule27_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef, d]
    rw [hrq]
    generalize (((env "a" * ((t) ^ (m))) + (env "b" * ((Interp.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))^p = P
    have wm := consecutive_deriv (t) (m-1)
    rw [show m-1+1=m by omega, ← em] at wm
    have wn := consecutive_deriv (t) (n-1)
    rw [show n-1+1=n by omega, ← en] at wn
    generalize t^(m-1) = M0 at wm ⊢
    generalize t^m = M at wm ⊢
    generalize t^(n-1) = N0 at wn ⊢
    generalize t^n = N at wn hnzlog logRight ⊢
    generalize (Interp.real.ln (env "c"*N))^(q-1) = L0 at ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- counterexample: The source admits a neighbourhood crossing the principal logarithm cut. The result is discontinuous there, as witnessed by OSR.NextMisc.rubi35r20Nondeg_counterexample_complex. -/
theorem rule27_nondegenerate_counterexample_complex : ¬ rule27_nondegenerate.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule27_nondegenerate.conditions rule27_nondegenerate.body rule27_nondegenerate.result
  let env : String → ℂ := fun s => if s="b" ∨ s="e" ∨ s="c" ∨ s="n" ∨ s="q" then 1 else 0
  have in1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ rule27_nondegenerate.conditions, g.Holds Interp.complex env := by
    norm_num [rule27_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, env, in1, i0, i1, i2]
  have nonzero : ∀ᶠ w in 𝓝 (-1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined Interp.complex (Function.update env "x" w) rule27_nondegenerate.body := by
    filter_upwards [nonzero] with w hw
    norm_num [rule27_nondegenerate, Defined, eval, Interp.complex, env, in1, i0, i1, i2, hw]
  have hc := (rule env guards (-1) hdom).2.continuousAt
  apply CalculusAudit.log_cut_discontinuous (z := -1) (by norm_num) (by norm_num)
  simpa [rule27_nondegenerate, eval, Interp.complex, env, in1, i0, i1, i2] using hc

end

section
open OSR OSR.Calculus

/-- integration.rubi_3_5_r20_nondegenerate_zero_scale over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rule27_nondegenerateZeroScale_real : rule27_nondegenerateZeroScale.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule27_nondegenerateZeroScale.conditions rule27_nondegenerateZeroScale.body rule27_nondegenerateZeroScale.result
  intro env hc t hF
  exact (show AntiderivHoldsUnder Interp.real "x" rule27_nondegenerate.conditions rule27_nondegenerate.body rule27_nondegenerate.result from rule27_nondegenerate_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem zpow_succ_of (A : 𝕜) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A ^ (k + 1) = A ^ k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_succ]

/-- **3.5 #21** with `b n q (p + 1) ≠ 0` and `r = q - 1`, over ℝ: `d/dx (a xᵐ + b log(c xⁿ)^q)
= a m xᵐ⁻¹ + b q n log(c xⁿ)^(q-1)/x`. -/
theorem rule28_nondegenerate_real : rule28_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
    rule28_nondegenerate.result rule28_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hW1 : (env "b" * env "n" * env "q" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule28_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : (env "b" * env "n" * env "q") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int 0)) (by simp [rule28_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrq : env "r" = env "q" + -1 * 1 := by
    have h := hc (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule28_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq, hkn] at h
  rcases hkr : intValue? (env "r") with _ | rr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq, hkn, hkr] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hkm
  have h_p : env "p" = (i : ℝ) := (intValue?_eq _ _).1 hkp
  have h_q : env "q" = (l : ℝ) := (intValue?_eq _ _).1 hkq
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hkn
  have h_r : env "r" = (rr : ℝ) := (intValue?_eq _ _).1 hkr
  have hrr : rr = l - 1 := by
    have : (rr : ℝ) = (l : ℝ) - 1 := by rw [← h_r, ← h_q, hrq]; ring
    exact_mod_cast this
  subst hrr
  have e1 : intValue? (env "p" + 1) = some (i + 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : intValue? (env "m" + -1 * 1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : intValue? (env "m" + -1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule28_nondegenerate.body →
      w ≠ 0 ∧ 0 < env "c" * w ^ j ∧ (l < 1 → Real.log (env "c" * w ^ j) ≠ 0) ∧ (i < 0 → (env "a" * w ^ k + env "b" * Real.log (env "c" * w ^ j) ^ l) ≠ 0) := by
    intro w h
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq, hkn, hkr, hm1, -Real.log_eq_zero] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | tauto | (trace_state; sorry)
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi'
    subst hi'
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [Defined, eval, Interp.real, hkm, hkq, hkn, e2, e2', -Real.log_eq_zero, h1, h2]
    exact ⟨fun h => h3 (by omega), i, hkp, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [rule28_nondegenerate, Defined, eval, Interp.real, recEnv, hkm, hkq, hkn, e1, hm1, -Real.log_eq_zero, h1, h2]
    exact ⟨⟨⟨fun h => h3 (by omega), fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hc0, hL1, hS0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (k - 1) * (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ^ i) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, hkq, hkn, hkp, e2, e2']
    have hEF : eval Interp.real (Function.update env "x" t) rule28_nondegenerate.body = (env "d" * t ^ k + env "e" * Real.log (env "c" * t ^ j) ^ (l - 1)) * (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ^ i * t⁻¹ := by
      simp [rule28_nondegenerate, eval, Interp.real, hkm, hkp, hkq, hkn, hkr, hm1]
      try ring
    set u1 := (env "b" * env "n" * env "q" * (env "p" + 1))⁻¹ with hu1_def
    set u2 := (env "b" * env "n" * env "q")⁻¹ with hu2_def
    have hU1 : (env "b" * env "n" * env "q" * (env "p" + 1)) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "b" * env "n" * env "q") * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval Interp.real (recEnv env (rule28_nondegenerate.integrals.map (·.1)) Φ "x" w) rule28_nondegenerate.result) =
        fun w => env "e" * (env "a" * w ^ k + env "b" * Real.log (env "c" * w ^ j) ^ l) ^ (i + 1) * u1 + -1 * (env "a" * env "e" * env "m" + -1 * env "b" * env "d" * env "n" * env "q") * u2 * Φ "I1" w := by
      funext w
      simp [rule28_nondegenerate, eval, Interp.real, recEnv, hkm, hkq, hkn, e1, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hLz : Real.log (env "c" * t ^ j) ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 1
      · exact Or.inl (hL1 h)
      · exact Or.inr (by omega)
    have hSz : (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ≠ 0 ∨ 0 ≤ i + 1 := by
      by_cases h : i < 0
      · exact Or.inl (hS0 h)
      · exact Or.inr (by omega)
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hc0
    have hLq := (hasDerivAt_zpow l _ hLz).comp t hlog
    have hxk := hasDerivAt_zpow k t (Or.inl ht0)
    have hS := (hxk.const_mul (env "a")).add (hLq.const_mul (env "b"))
    have hSp := (hasDerivAt_zpow (i + 1) _ hSz).comp t hS
    refine (((hSp.const_mul (env "e")).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have htX := Toolkit.mul_div_of_log_monomial _ t j hc0
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    generalize (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ^ i = Sp
    try rw [show t ^ k = t ^ (k - 1) * t by rw [← zpow_succ_of _ _ (Or.inl ht0), sub_add_cancel]]
    generalize t ^ (k - 1) = R
    generalize Real.log (env "c" * t ^ j) ^ (l - 1) = Lq1
    generalize (j : ℝ) / t = X at htX ⊢
    generalize t⁻¹ = ti at hti ⊢
    clear_value u1 u2
    simp only [h_m, h_p, h_q, h_n] at hU1 hU2 ⊢
    push_cast
    linear_combination Sp * ((env "e" * (env "a" * (k : ℝ) * R + env "b" * (l : ℝ) * Lq1 * X) * u2) * hU1 + (-(env "e" * (env "a" * (k : ℝ) * R + env "b" * (l : ℝ) * Lq1 * X) * ((i : ℝ) + 1) * u1) + env "e" * Lq1 * ti + env "d" * R) * hU2 + (-(env "d" * R) - env "e" * u2 * env "b" * (l : ℝ) * Lq1 * X) * hti + (env "e" * u2 * env "b" * (l : ℝ) * Lq1 * ti) * htX)

end

section
open OSR OSR.Calculus

/-- integration.rubi_3_5_r21_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rule28_nondegenerateConstantLogTerm_real : rule28_nondegenerateConstantLogTerm.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule28_nondegenerateConstantLogTerm.conditions rule28_nondegenerateConstantLogTerm.body rule28_nondegenerateConstantLogTerm.result rule28_nondegenerateConstantLogTerm.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" rule28_nondegenerate.conditions rule28_nondegenerate.body rule28_nondegenerate.result rule28_nondegenerate.integrals from rule28_nondegenerate_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule30_nondegenerate_real : rule30_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule30_nondegenerate.conditions rule30_nondegenerate.body rule30_nondegenerate.result rule30_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have heq := hc (.eq (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "q"))) (.int 0)) (by simp [rule30_nondegenerate])
  simp [Cond.Holds, Defined, eval] at heq
  have hN0 := hc (.ne (.var "a") (.int 0)) (by simp [rule30_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hN0
  have hN1 := hc (.ne (.var "n") (.int 0)) (by simp [rule30_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hN1
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, Interp.real, hm1, hk_n] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq _ _).1 hk_n
  rcases hk_q : intValue? (env "q") with _ | s
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, Interp.real, hm1, hk_n, hk_q] at h
  have h_q : env "q" = (s : ℝ) := (intValue?_eq _ _).1 hk_q
  have hi0 : i ≠ 0 := by intro h; apply hN1; rw [h_n, h]; simp
  have hw0 : ∀ w : ℝ, 0 < env "c" * w ^ i → w ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact lt_irrefl 0 h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule30_nondegenerate.body →
      0 < env "c" * w ^ i ∧ (s < 0 → ¬Real.log (env "c" * w ^ i) = 0) ∧ ¬(env "a" * w + env "b" * Real.log (env "c" * w ^ i) ^ s) = 0 := by
    intro w h
    simp [rule30_nondegenerate, Defined, eval, Interp.real, hk_n, hk_q, hm1, h2, -Real.log_eq_zero] at h
    first | exact ⟨h.1.2, h.2.1.2, h.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    simp [Defined, eval, Interp.real, hk_n, hk_q, hm1, -Real.log_eq_zero]
    first | exact ⟨⟨⟨fun _ => hw0 w h1, h1⟩, h2'⟩, hw0 w h1, h3⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    simp [rule30_nondegenerate, Defined, eval, Interp.real, recEnv, hk_n, hk_q, hm1, hN0, -Real.log_eq_zero]
    first | exact ⟨⟨fun _ => hw0 w h1, h1⟩, ⟨⟨fun _ => hw0 w h1, h1⟩, h2'⟩, h3⟩ | (trace_state; sorry)
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hpos, hL0', hU0⟩ := hD t hF.self_of_nhds
    have ht0 := hw0 t hpos
    have hL0 : Real.log (env "c" * t ^ i) ≠ 0 ∨ 0 ≤ s := by
      by_cases h : s < 0
      · exact Or.inl (hL0' h)
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (1 * (t * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hk_n, hk_q, hm1]
    have hEF : eval Interp.real (Function.update env "x" t) rule30_nondegenerate.body = (env "d" + env "e" * Real.log (env "c" * t ^ i)) * ((env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s) ^ 2)⁻¹ := by
      simp [rule30_nondegenerate, eval, Interp.real, hk_n, hk_q, hm1, h2]
    have hfun : (fun w => eval Interp.real (recEnv env (rule30_nondegenerate.integrals.map (·.1)) Φ "x" w) rule30_nondegenerate.result) =
        fun w => -1 * env "e" * Real.log (env "c" * w ^ i) * (env "a" * (env "a" * w + env "b" * Real.log (env "c" * w ^ i) ^ s))⁻¹ + (env "d" + env "e" * env "n") * (env "a")⁻¹ * Φ "I1" w := by
      funext w
      simp [rule30_nondegenerate, eval, Interp.real, recEnv, hk_n, hk_q, hm1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hL := Toolkit.hasDerivAt_log_monomial (env "c") t i hpos
    have hLq := HasDerivAt.comp t (hasDerivAt_zpow s _ hL0) hL
    have hU : HasDerivAt (fun w => (env "a" * w + env "b" * Real.log (env "c" * w ^ i) ^ s)) (env "a" * 1 + env "b" * ((s : ℝ) * Real.log (env "c" * t ^ i) ^ (s - 1) * ((i : ℝ) / t))) t :=
      ((hasDerivAt_id' t).const_mul (env "a")).add (hLq.const_mul (env "b"))
    have hAU0 : env "a" * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s) ≠ 0 := mul_ne_zero hN0 hU0
    have hInv := (hU.const_mul (env "a")).inv hAU0
    have hT1 := hL.const_mul (-1 * env "e")
    refine ((hT1.mul hInv).add (hΦ'.const_mul _)).congr_deriv ?_
    have k1 : (s : ℝ) * Real.log (env "c" * t ^ i) ^ (s - 1) * Real.log (env "c" * t ^ i) = (s : ℝ) * Real.log (env "c" * t ^ i) ^ s := by
      rcases em (s = 0) with h0 | h0
      · subst h0; simp
      · have h' : Real.log (env "c" * t ^ i) ≠ 0 ∨ 0 ≤ s - 1 := by
          by_cases h : s < 0
          · exact Or.inl (hL0' h)
          · exact Or.inr (by omega)
        rw [show Real.log (env "c" * t ^ i) ^ s = Real.log (env "c" * t ^ i) ^ (s - 1) * Real.log (env "c" * t ^ i) by rw [← S3.integrationRec97_zpow_succ_of _ _ h', sub_add_cancel]]
        ring
    have hUU : (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s) * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ = 1 := mul_inv_cancel₀ hU0
    have haa : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ hN0
    have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    have r2 : ((env "a" * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)) ^ 2)⁻¹ = (env "a")⁻¹ ^ 2 * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ ^ 2 := by rw [mul_pow, mul_inv, inv_pow, inv_pow]
    have r1 : (env "a" * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s))⁻¹ = (env "a")⁻¹ * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ := mul_inv _ _
    have r3 : (t * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s))⁻¹ = t⁻¹ * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ := mul_inv _ _
    have r4 : ((env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s) ^ 2)⁻¹ = (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ ^ 2 := (inv_pow _ _).symm
    simp only [div_eq_mul_inv, Pi.inv_apply]
    rw [r2, r1, r3, r4]
    generalize (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ = ui at hUU ⊢
    generalize (env "a")⁻¹ = ai at haa ⊢
    generalize t⁻¹ = ti at htt ⊢
    generalize Real.log (env "c" * t ^ i) ^ (s - 1) = M at k1 ⊢
    generalize Real.log (env "c" * t ^ i) ^ s = Lq at k1 hUU ⊢
    generalize Real.log (env "c" * t ^ i) = Lg at k1 ⊢
    simp only [h_n, h_q] at heq ⊢
    linear_combination (env "a" * ai ^ 2 * env "b" * env "e" * (i : ℝ) * ti * ui ^ 2) * k1 + (ui * (ai * ti - ui)) * heq +
      (env "e" * (i : ℝ) * (s : ℝ) * ui * ai * ti) * hUU +
      (env "e" * ui ^ 2 * (Lg * env "a" * ai + Lg + Lq * ai * env "b" * (i : ℝ) * (s : ℝ) * ti) - env "e" * (i : ℝ) * (s : ℝ) * ui ^ 2 * t * ti) * haa +
      (-env "e" * (i : ℝ) * (s : ℝ) * ui ^ 2) * htt

end

section
open OSR OSR.Calculus

/-- integration.rubi_3_5_r23_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rule30_nondegenerateConstantLogTerm_real : rule30_nondegenerateConstantLogTerm.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule30_nondegenerateConstantLogTerm.conditions rule30_nondegenerateConstantLogTerm.body rule30_nondegenerateConstantLogTerm.result rule30_nondegenerateConstantLogTerm.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" rule30_nondegenerate.conditions rule30_nondegenerate.body rule30_nondegenerate.result rule30_nondegenerate.integrals from rule30_nondegenerate_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, c = 1, e = 1, m = 1, q = 2, r = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi35r19_counterexample_real and rubi35r19_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule26_counterexample_real : ¬ rule26.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule26.conditions rule26.body rule26.result rule26.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "m" ∨ s = "r" then 1 else if s = "q" then 2 else 0) (1 : ℝ) (by simp [rule26, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule26, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (fun h w => w * (((rule26.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "m" ∨ s = "r" then 1 else if s = "q" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule26, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule26, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, c = 1, e = 1, m = 1, q = 2, r = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi35r19_counterexample_real and rubi35r19_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule26_counterexample_complex : ¬ rule26.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule26.conditions rule26.body rule26.result rule26.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "m" ∨ s = "r" then 1 else if s = "q" then 2 else 0) (1 : ℂ) (by simp [rule26, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule26, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (fun h w => w * (((rule26.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "m" ∨ s = "r" then 1 else if s = "q" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule26, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule26, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at c = 1, d = 1, e = 1, m = 1, p = 1, q = 2, r = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi35r20_counterexample_real and rubi35r20_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule27_counterexample_real : ¬ rule27.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule27.conditions rule27.body rule27.result
  refine not_antiderivHoldsUnder (fun s => if s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "m" ∨ s = "p" ∨ s = "r" then 1 else if s = "q" then 2 else 0) (1 : ℝ) (by simp [rule27, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule27, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4]) ?_
  intro h
  simp [rule27, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

/-- counterexample: at c = 1, d = 1, e = 1, m = 1, p = 1, q = 2, r = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi35r20_counterexample_real and rubi35r20_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule27_counterexample_complex : ¬ rule27.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule27.conditions rule27.body rule27.result
  refine not_antiderivHoldsUnder (fun s => if s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "m" ∨ s = "p" ∨ s = "r" then 1 else if s = "q" then 2 else 0) (1 : ℂ) (by simp [rule27, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule27, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4]) ?_
  intro h
  simp [rule27, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

/-- counterexample: at a = 1, c = 1, e = 1, m = 1, p = 1, q = 2, r = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi35r21_counterexample_real and rubi35r21_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule28_counterexample_real : ¬ rule28.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule28.conditions rule28.body rule28.result rule28.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "m" ∨ s = "p" ∨ s = "r" then 1 else if s = "q" then 2 else 0) (1 : ℝ) (by simp [rule28, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule28, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (fun h w => w * (((rule28.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "m" ∨ s = "p" ∨ s = "r" then 1 else if s = "q" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule28, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, c = 1, e = 1, m = 1, p = 1, q = 2, r = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi35r21_counterexample_real and rubi35r21_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule28_counterexample_complex : ¬ rule28.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule28.conditions rule28.body rule28.result rule28.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "m" ∨ s = "p" ∨ s = "r" then 1 else if s = "q" then 2 else 0) (1 : ℂ) (by simp [rule28, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule28, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (fun h w => w * (((rule28.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "m" ∨ s = "p" ∨ s = "r" then 1 else if s = "q" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule28, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at b = 1, c = 2, e = 1, f = 1, m = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi35r22_counterexample_real and rubi35r22_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule29_counterexample_real : ¬ rule29.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule29.conditions rule29.body rule29.result
  refine not_antiderivHoldsUnder (fun s => if s = "b" ∨ s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "q" then 1 else if s = "c" then 2 else 0) (1 : ℝ) (by simp [rule29, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule29, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4]) ?_
  intro h
  simp [rule29, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

/-- counterexample: at b = 1, c = 2, e = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi35r23_counterexample_real and rubi35r23_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule30_counterexample_real : ¬ rule30.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule30.conditions rule30.body rule30.result rule30.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "e" ∨ s = "q" then 1 else if s = "c" then 2 else 0) (1 : ℝ) (by simp [rule30, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (Eventually.of_forall fun w => by simp [rule30, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (fun h w => w * (((rule30.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" ∨ s = "e" ∨ s = "q" then 1 else if s = "c" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule30, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule30, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 1, c = 2, e = 1, f = 1, m = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi35r22_counterexample_real and rubi35r22_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule29_counterexample_complex : ¬ rule29.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule29.conditions rule29.body rule29.result
  refine not_antiderivHoldsUnder (fun s => if s = "b" ∨ s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "q" then 1 else if s = "c" then 2 else 0) (1 : ℂ) (by simp [rule29, Cond.Holds, Defined, eval, Interp.complex, clog2, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3, Toolkit.integrationRec25_ivnat, Toolkit.integrationRec25_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule29, Defined, eval, Interp.complex, clog2, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3, Toolkit.integrationRec25_ivnat, Toolkit.integrationRec25_ivneg, Toolkit.integrationRec25_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ?_
  intro h
  simp [rule29, Defined, eval, Interp.complex, clog2, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3, Toolkit.integrationRec25_ivnat, Toolkit.integrationRec25_ivneg] at h <;> norm_num at h

/-- counterexample: at b = 1, c = 2, e = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi35r23_counterexample_real and rubi35r23_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule30_counterexample_complex : ¬ rule30.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule30.conditions rule30.body rule30.result rule30.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "e" ∨ s = "q" then 1 else if s = "c" then 2 else 0) (1 : ℂ) (by simp [rule30, Cond.Holds, Defined, eval, Interp.complex, clog2, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3, Toolkit.integrationRec25_ivnat, Toolkit.integrationRec25_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule30, Defined, eval, Interp.complex, clog2, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3, Toolkit.integrationRec25_ivnat, Toolkit.integrationRec25_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (fun h w => w * (((rule30.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "e" ∨ s = "q" then 1 else if s = "c" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule30, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule30, Defined, eval, Interp.complex, clog2, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3, Toolkit.integrationRec25_ivnat, Toolkit.integrationRec25_ivneg, Toolkit.integrationRec25_ivm6, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem toInt?_neg_one (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt?_two (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt?_four (I : Interp 𝕜) : I.toInt? (4 : 𝕜) = some 4 :=
  (I.toInt?_eq _ _).2 (by simp)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.5 #21: rewriting as another integral. -/
theorem rubi35r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions
      rule28_nondegenerate.body rule28_nondegenerate.result
      rule28_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule28_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, hn2, ⟨⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩, ⟨hn7, hn8⟩, hn9⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_of_closed_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd2.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp'
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_shift hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  have hp3 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + (-1)) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  generalize hz9 : a * W6 + b * W4 = z9 at *
  generalize hw1 : a * e * m + -(b * d * n * q) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz9
  grind

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real :=
  rubi35r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #23: rewriting as another integral. -/
theorem rubi35r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body rule30_nondegenerate.result
      rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (x * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_of_closed_neg_one hbf
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬a = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (a * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_of_closed_neg_one hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).fun_mul (((((hasDerivAt_id' t).const_mul _).fun_add
    ((K.hasDerivAt_comp' (f := fun v => I.ln (c * P.pow v n)) hbe.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _)).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize P.pow (I.ln (c * P.pow t n)) q = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz6 : (a * t + b * W1) ^ 2 = z6 at *
  field_simp
  subst hz6
  grind

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real :=
  rubi35r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #20: closed form. -/
theorem rubi35r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" rule27_nondegenerate.conditions
      rule27_nondegenerate.body rule27_nondegenerate.result := by
  intro env hcs t hF
  simp [rule27_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, he2, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_of_closed_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp'
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_shift hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hp1 hp2
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz9 : a * W5 + b * W4 = z9 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rule27_nondegenerate_fractional_real : rule27_nondegenerate.HoldsF .real :=
  rubi35r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #20: closed form. -/
theorem zeroPrimitive_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" rule27_nondegenerateZeroScale.conditions
      rule27_nondegenerateZeroScale.body rule27_nondegenerateZeroScale.result := by
  intro env hcs t hF
  simp [rule27_nondegenerateZeroScale, rule27_nondegenerate, CondF, DefinedF, evalF]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, he2, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, he3⟩ := hcs
  subst he1
  subst he3
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_of_closed_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp'
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_shift hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hp1 hp2
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz9 : a * W5 + b * W4 = z9 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rule27_nondegenerateZeroScale_fractional_real : rule27_nondegenerateZeroScale.HoldsF .real :=
  zeroPrimitive_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #21: rewriting as another integral. -/
theorem rubi35r21NondegConstant_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule28_nondegenerateConstantLogTerm.conditions
      rule28_nondegenerateConstantLogTerm.body rule28_nondegenerateConstantLogTerm.result
      rule28_nondegenerateConstantLogTerm.integrals := by
  intro env hcs t hF
  simp [rule28_nondegenerateConstantLogTerm, rule28_nondegenerate, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "CondF" = CondF, env "Lp38Algebra" = Lp38Algebra, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "e" = e, env "env" = env, env "m" = m, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, hn2, ⟨⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩, ⟨⟨hn7, hn8⟩, hn9⟩, -⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_of_closed_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd2.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp'
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_shift hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  have hp3 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + (-1)) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  generalize hz9 : a * W6 + b * W4 = z9 at *
  generalize hw1 : a * e * m + -(b * d * n * q) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz9
  grind

theorem rule28_nondegenerateConstantLogTerm_fractional_real : rule28_nondegenerateConstantLogTerm.HoldsF .real :=
  rubi35r21NondegConstant_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #23: rewriting as another integral. -/
theorem rubi35r23NondegConstant_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerateConstantLogTerm.conditions
      rule30_nondegenerateConstantLogTerm.body rule30_nondegenerateConstantLogTerm.result
      rule30_nondegenerateConstantLogTerm.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerateConstantLogTerm, rule30_nondegenerate, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "CondF" = CondF, env "Lp38Algebra" = Lp38Algebra, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "e" = e, env "env" = env, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (x * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_of_closed_neg_one hbf
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬a = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (a * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_of_closed_neg_one hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).fun_mul (((((hasDerivAt_id' t).const_mul _).fun_add
    ((K.hasDerivAt_comp' (f := fun v => I.ln (c * P.pow v n)) hbe.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _)).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize P.pow (I.ln (c * P.pow t n)) q = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz6 : (a * t + b * W1) ^ 2 = z6 at *
  field_simp
  subst hz6
  grind

theorem rule30_nondegenerateConstantLogTerm_fractional_real : rule30_nondegenerateConstantLogTerm.HoldsF .real :=
  rubi35r23NondegConstant_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

end

end OSR.Rubi.S3_5
