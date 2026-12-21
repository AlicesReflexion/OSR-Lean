module

public import OSR.Calculus
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

abbrev lp50ProductWitnesses_Active {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ c∈r.conditions,c.Holds I env) ∧
    (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) r.body) ∧ eval I env r.body≠0

def qenv (s : String) : ℝ := if s="n" then -1 else if s="b" then 0 else 1

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

def lp50ProductWitnesses_sample (a n : K) (s : String) : K :=
  if s="a" ∨ s="b" then a else if s="n" then n else 1

end

end OSR.Toolkit
