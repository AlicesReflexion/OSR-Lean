module

public import OSR.Export
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.RecLin
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TrinomialSupport
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! Checks of rules (algebraic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

namespace OSR.Toolkit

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

end OSR.Toolkit
