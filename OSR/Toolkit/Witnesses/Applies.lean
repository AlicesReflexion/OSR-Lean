module

public import OSR.Toolkit.MathlibImports
public import OSR.Calculus

@[expose] public section
noncomputable section

/-! What it means that a rule applies at a sample point: its conditions hold, and its integrand is defined near the point (in some forms, also nonzero). One definition for each family of checks. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def lp54AngleDomains_Active {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g ∈ r.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def next2Samples_Admissible (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ h ∈ r.conditions, h.Holds Interp.real env) ∧
  ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) r.body

def finalAlgWitness_Admits {K : Type} [NontriviallyNormedField K] (I : Interp K) (R : CRule) (env : String → K) (t : K) : Prop :=
  (∀ g ∈ R.conditions, g.Holds I env) ∧ ∀ᶠ v in 𝓝 t, Defined I (Function.update env R.x v) R.body

def finalScaledAngleWitness_Feasible {R : Type} [NontriviallyNormedField R] (I : Interp R) (r : CRule)
    (env : String → R) (t : R) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I env) ∧
    ∀ᶠ w in 𝓝 t, Defined I (Function.update env "x" w) r.body

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

def lp55AngleWitnesses_Active (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g∈r.conditions,g.Holds I env) ∧
    (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

end

section
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic

def finalInverseExamples_Feasible (r : CRule) (ρ : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
    ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update ρ "x" v) r.body

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

def lp55QuadraticWitnesses_Active (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g∈r.conditions,g.Holds I env) ∧
    (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
open Lean.Parser.Tactic

def finalTrigPowersWitness_Feasible (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) r.body

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def nextMiscWitnesses_Admissible {K : Type} [NontriviallyNormedField K] (I : Interp K) (R : CRule) : Prop :=
  ∃ env : String → K, (∀ g ∈ R.conditions, g.Holds I env) ∧
    ∃ t : K, ∀ᶠ w in 𝓝 t, Defined I (Function.update env "x" w) R.body

def finalExamples_Admits {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (ρ : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I ρ) ∧ ∀ᶠ w in 𝓝 t, Defined I (Function.update ρ r.x w) r.body

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

def lp50AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0

def lp45AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0

def lp46AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0

def lp47AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0

def lp48AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0

def lp49AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0

def lp51AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0

end

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus Filter Topology

def lp52ElementaryWitnesses_AdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0

end

end OSR.Toolkit
