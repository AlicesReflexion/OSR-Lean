module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! Lemmas shared by the proofs of the exponential sections. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def lp47NestedRefutation_sample (s : String) : K := if s="F" then 2 else if s="b" then 0 else 1

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- A function with derivatives near `t` that is integer-valued near `t` has zero
derivative near `t`. -/
theorem eventually_deriv_zero (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) {g g' : 𝕜 → 𝕜} {t : 𝕜}
    (hd : ∀ᶠ w in 𝓝 t, HasDerivAt g (g' w) w) (hI : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, g w = n) :
    ∀ᶠ w in 𝓝 t, g' w = 0 := by
  filter_upwards [hd, hI.eventually_nhds] with w hdw hIw
  exact deriv_eq_zero_of_eventually hdw (eventually_eq_of_int hint hdw.continuousAt hIw)

theorem exists_ne_of_eventually {p : 𝕜 → Prop} {t : 𝕜} (h : ∀ᶠ w in 𝓝 t, p w) :
    ∃ w, w ≠ t ∧ p w := by
  obtain ⟨w, hw, hw'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {t}ᶜ ∈ 𝓝[≠] t)).exists
  exact ⟨w, hw', hw⟩

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted

abbrev g1 := Cond.int Statements.e1

abbrev g2 := Cond.int Statements.e2

def lp49ExpSplit_repaired := {Rubi.S2_3.rule83 with id:=Rubi.S2_3.rule83.id++"_nondegenerate",conditions:=[g1,g2]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]

theorem lp49ExpSplit_necessary (I : Interp K) (env : String → K) (t : K)
    (dom : Defined I (Function.update env "x" t) Statements.lp49ExpSplit_residual) :
    g1.Holds I env ∧ g2.Holds I env := by
  obtain ⟨⟨_,_,h1,n,hn,_⟩,_,h2,m,hm,_⟩ := dom
  exact ⟨by simpa [Cond.Holds,Defined,eval] using
           (show ∃ k, I.toInt? (env "a"*env "v")=some k from ⟨n,by simpa [eval] using hn⟩),
         ⟨by simpa [Defined,eval] using h2, ⟨m,by simpa [eval] using hm⟩⟩⟩

theorem lp49ExpSplit_native (f z a b v : ℂ) (hf : f≠0) (hz : z≠0) :
    f^(a*(v+b*Complex.log z))=f^(a*v)*z^(a*b*Complex.log f) := by
  simp only [Complex.cpow_def_of_ne_zero hf,Complex.cpow_def_of_ne_zero hz,← Complex.exp_add]
  congr 1
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The derivative of `F^(g v)`. -/
theorem hasDerivAt_expo {I : Interp 𝕜} {P : PowerExt I} {F L g' t : 𝕜} {g : 𝕜 → 𝕜}
    (h : ∀ p, P.powDefined F p ∧ HasDerivAt (fun q => P.pow F q) (P.pow F p * L) p)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun v => P.pow F (g v)) (P.pow F (g t) * L * g') t :=
  (h (g t)).2.comp t hg

theorem hasDerivAt_square (c d t : 𝕜) :
    HasDerivAt (fun v => (c + d * v) ^ 2) (2 * (c + d * t) * d) t :=
  ((hasDerivAt_linear_of c d t).pow 2).congr_deriv (by norm_num)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- `a + b v + c v^2` is not constant near a point unless `c = 0`. -/
theorem quadratic_rigid {a b c t s : 𝕜}
    (h : ∀ᶠ v in 𝓝 t, a + b * v + c * v ^ 2 = s) : c = 0 := by
  have h1 : ∀ᶠ v in 𝓝 t, b + 2 * c * v = 0 := h.eventually_nhds.mono fun v hv =>
    ((((hasDerivAt_linear_of a b v).add ((hasDerivAt_pow 2 v).const_mul c)).congr_deriv
      (by norm_num; ring)).unique ((hasDerivAt_const v s).congr_of_eventuallyEq hv))
  have h2 := (hasDerivAt_linear_of b (2 * c) t).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq
    h1)
  simpa using h2

end

section
open OSR OSR.Calculus Filter Topology

abbrev sourceNestedPower_v (s : String) : Expr := .var s

abbrev sourceNestedPower_add (a b : Expr) : Expr := .app2 .add a b

abbrev sourceNestedPower_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev sourceNestedPower_pow (a b : Expr) : Expr := .pow a b

abbrev inv (a : Expr) : Expr := sourceNestedPower_pow a (.int (-1))

abbrev body : Expr := sourceNestedPower_pow (sourceNestedPower_pow (sourceNestedPower_v "F") (sourceNestedPower_mul (sourceNestedPower_v "c")
  (sourceNestedPower_add (sourceNestedPower_v "a") (sourceNestedPower_mul (sourceNestedPower_v "b") (sourceNestedPower_v "x"))))) (sourceNestedPower_v "n")

end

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
