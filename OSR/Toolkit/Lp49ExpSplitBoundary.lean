module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.Lp49ExpSplit
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.Lp49ExpSplit

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def lp49ExpSplitBoundary_sample (f z v : K) (s : String) : K :=
  if s="F" then f else if s="z" then z else if s="v" then v else 1

theorem noninteger (I : Interp K) : ¬ ∃ n : ℤ, I.toInt? (1/2:K)=some n := by
  rintro ⟨n,hn⟩
  have eq := (I.toInt?_eq ..).1 hn
  have doubled : (1:K)=((2*n:ℤ):K) := by push_cast;linear_combination 2*eq
  have bad : (1:ℤ)=2*n := by exact_mod_cast doubled
  omega

/-- Each missing guard has its own nonzero defined Statements.lp49ExpSplit_input. The other guard
continues to hold in each counterexample. -/
theorem witnesses (I : Interp K) (E : K) (h1 : I.lnDefined 1 ∧ I.ln 1=0)
    (he : I.lnDefined E ∧ I.ln E=1/2) :
    (∃ env : String → K, g1.Holds I env ∧ ¬ g2.Holds I env ∧
        (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) Statements.lp49ExpSplit_input) ∧ eval I env Statements.lp49ExpSplit_input=1) ∧
    (∃ env : String → K, g2.Holds I env ∧ ¬ g1.Holds I env ∧
        (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) Statements.lp49ExpSplit_input) ∧ eval I env Statements.lp49ExpSplit_input=1) := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  have halves : (2:K)⁻¹ + 2⁻¹=1 := by ring
  have half := noninteger I
  constructor
  · refine ⟨lp49ExpSplitBoundary_sample E 1 0,?_,?_,?_,?_⟩
    · simp [Cond.Holds,lp49ExpSplitBoundary_sample,Defined,eval,zero]
    · simpa [Cond.Holds,lp49ExpSplitBoundary_sample,Defined,eval,he.1,he.2] using half
    · filter_upwards with z
      simp [lp49ExpSplitBoundary_sample,Defined,eval,h1.1,h1.2,zero]
    · simp [lp49ExpSplitBoundary_sample,eval,h1.2,zero]
  · refine ⟨lp49ExpSplitBoundary_sample 1 E (1/2),?_,?_,?_,?_⟩
    · simp [Cond.Holds,lp49ExpSplitBoundary_sample,Defined,eval,h1.1,h1.2,zero]
    · simpa [Cond.Holds,lp49ExpSplitBoundary_sample,Defined,eval] using half
    · filter_upwards with z
      simp [lp49ExpSplitBoundary_sample,Defined,eval,he.1,he.2,halves,one]
    · simp [lp49ExpSplitBoundary_sample,eval,he.2,halves,one]

end

end OSR.Toolkit
