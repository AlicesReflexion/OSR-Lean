module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_6

section
open OSR OSR.Calculus

def rule7_nondegenerate : CRule := {rule7 with
  id := rule7.id ++ "_nondegenerate"
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (0)), .int (.var "p")] ++ [.ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem atanLinFixed_step (I : Interp K) : WeightedStep I rule7_nondegenerate.conditions rule7_nondegenerate.body rule7_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs rule7_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have hd := gs rule7_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule7_nondegenerate,rule7,Cond.Holds,Defined,eval] at hd
  project [rule7_nondegenerate,rule7,_root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff,weightedEnv,Defined,eval,two,neg,hj,hd] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*x⁻¹ = env "d"*(1 + env "c"*x*(env "d")⁻¹)/x := by
    field_simp [hx,hd]
    ring
  have law := Toolkit.lp55AngleProofs_factor _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  constructor
  · exact by grind
  · rw [law.2]
    ring

theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := scaled (by decide) (atanLinFixed_step .real)

theorem rule7_nondegenerate_complex : rule7_nondegenerate.Holds .complex := scaled (by decide) (atanLinFixed_step .complex)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def setting (scale : K) (s : String) : K :=
  if s="d" then scale else if s="p" ∨ s="u" then 1 else 0

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem scaleNecessary (r : CRule) (member : r=rule7 ∨ r=S7_3_6.rule9) (I : Interp K)
    (env : String → K) (x : K)
    (src : Defined I (Function.update env "x" x) r.integrals[0]!.2) : env "d"≠0 := by
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  intro z
  rcases member with h|h <;> subst r <;> simp [rule7,S7_3_6.rule9,Defined,eval,z,neg] at src

theorem falseAt (I : Interp K) (r : CRule) (hr : r=rule7 ∨ r=S7_3_6.rule9)
    (angle : (I.arctanDefined 0 ∨ r=S7_3_6.rule9) ∧ (I.fnDefined .arctanh 0 ∨ r=rule7)) :
    ¬ AntiderivRecHolds I r.x r.conditions r.body r.result r.integrals := by
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  apply not_antiderivRecHolds_integrand (setting 0) (1:K)
  · rcases hr with h|h <;> subst r <;> projectNum [rule7,S7_3_6.rule9,setting,Cond.Holds,Defined,eval,two,one]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:K)≠0)] with v hv
    rcases hr with h|h <;> subst r <;> projectNum [rule7,S7_3_6.rule9,setting,Defined,eval,one,neg,hv] <;>
      grind [rule7,S7_3_6.rule9]
  · refine ⟨r.integrals[0]!,?_,?_⟩
    · rcases hr with h|h <;> subst r <;> exact List.Mem.head _
    · intro hd
      have ex : r.x="x" := by rcases hr with h|h <;> subst r <;> rfl
      rw [ex] at hd
      exact scaleNecessary r hr I (setting 0) 1 hd (by simp [setting])

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_6_r13 with non-degeneracy conditions (numerically checked) -/
def rule13_nondegenerate : CRule where
  id := "integration.rubi_5_3_6_r13_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int (-1))))
  independent := ["a", "c", "d", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0)]
  priority := 12023
  description := "RUBI 5.3.6 #13"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:13" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#13"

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

theorem rule13_nondegenerate_real : rule13_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
    rule13_nondegenerate.result
  intro env hc t _
  have hW : env "a" * env "c" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0))
      (by simp [rule13_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "d" = env "a" ^ 2 * env "c" := by
    have h := hc (.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")))
      (by simp [rule13_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨ha, hcz⟩, hn⟩ := hW'
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rule13_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, ha, hcz, hn]
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule13_nondegenerate.result) =
        fun w => Real.exp (env "n" * Real.arctan (env "a" * w)) *
          (env "a" * env "c" * env "n")⁻¹ := by
      funext w; simp [rule13_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one]
    have hE : eval Interp.real (Function.update env "x" t) rule13_nondegenerate.body =
        Real.exp (env "n" * Real.arctan (env "a" * t)) * (env "c" + env "d" * t ^ 2)⁻¹ := by
      simp [rule13_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hE]
    have hA := ((Real.hasDerivAt_arctan' _).comp t
      ((hasDerivAt_id' t).const_mul (env "a"))).const_mul (env "n")
    refine ((hA.exp).mul_const _).congr_deriv ?_
    have hpos : 0 < 1 + (env "a" * t) ^ 2 := by positivity
    rw [hrel]
    simp only [Function.comp_apply]
    field_simp

end

end OSR.Rubi.S5_3_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S5_3_6.rule7_complex : OSR.Rubi.S5_3_6.rule7.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S5_3_6.rule7_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_3_6.rule7, OSR.Rubi.S5_3_6.rule7_nondegenerate]) (by simp)
    OSR.Rubi.S5_3_6.rule7_nondegenerate_complex

theorem OSR.Rubi.S5_3_6.rule7_real : OSR.Rubi.S5_3_6.rule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_3_6.rule7_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_3_6.rule7, OSR.Rubi.S5_3_6.rule7_nondegenerate]) (by simp)
    OSR.Rubi.S5_3_6.rule7_nondegenerate_real

theorem OSR.Rubi.S5_3_6.rule13_real : OSR.Rubi.S5_3_6.rule13.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_3_6.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S5_3_6.rule13, OSR.Rubi.S5_3_6.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c"))) (by simp [OSR.Rubi.S5_3_6.rule13])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule13])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule13])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_3_6.rule13])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_6.rule13_nondegenerate_real
