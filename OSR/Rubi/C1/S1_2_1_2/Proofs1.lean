module

public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationNear
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Proofs6
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PerfectSquarePower
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus
public import OSR.Rubi.C1.S1_2_1_2.RuleLemmas

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

section

open OSR OSR.Calculus

def rule1_nondegenerate : CRule := {rule1 with
  id := rule1.id ++ "_nondegenerate", conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.FractionalPower.CondF _root_.OSR.FractionalPower.DefinedF _root_.OSR.FractionalPower.evalF _root_.OSR.FractionalPower.PowerExt.real _root_.OSR.FractionalPower.PowerExt.complex _root_.OSR.Interp.real
  _root_.OSR.Interp.complex Function.update _root_.OSR.Toolkit.Statements.trinomialWeight_coeff _root_.OSR.Toolkit.Statements.trinomialWeight_weight
  _root_.OSR.Toolkit.Statements.trinomial _root_.OSR.Toolkit.Statements.xn _root_.OSR.Toolkit.Statements.total _root_.OSR.Rubi.S1_2_1_2.rule1

/-- Release 1.2.1.2 #1 with its nondegeneracy condition: at `a = d = 1`, all other constants `0`,
the integrand is `1`, but the integral contains `(b / 2 + c x)^(2 p)`, a power of `0`. -/
theorem rule1_nondegenerate_fractional_counterexample_real : ¬rule1_nondegenerate.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "d" then 1 else if s = "a" then 1 else 0
  have hcs : ∀ c ∈ rule1_nondegenerate.conditions, FractionalPower.CondF Interp.real FractionalPower.PowerExt.real env c := by
    simp [rule1_nondegenerate, env]
    exact ⟨⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), FractionalPower.DefinedF Interp.real FractionalPower.PowerExt.real (Function.update env "x" v)
      rule1_nondegenerate.body := by
    simp [rule1_nondegenerate, env]
    filter_upwards with v using Or.inl ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩
  have hI := ((h env hcs (1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule1_nondegenerate, env] at hI

/-- The same constants over `ℂ`. -/
theorem rule1_nondegenerate_fractional_counterexample_complex : ¬rule1_nondegenerate.HoldsF .complex :=
  by
  intro h
  let env : String → ℂ := fun s => if s = "d" then 1 else if s = "a" then 1 else 0
  have hcs : ∀ c ∈ rule1_nondegenerate.conditions, FractionalPower.CondF Interp.complex FractionalPower.PowerExt.complex env
    c := by
    simp [rule1_nondegenerate, env]
    exact ⟨⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), FractionalPower.DefinedF Interp.complex FractionalPower.PowerExt.complex (Function.update env "x" v)
      rule1_nondegenerate.body := by
    simp [rule1_nondegenerate, env]
    filter_upwards with v using Or.inl ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩
  have hI := ((h env hcs (1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule1_nondegenerate, env] at hI

end

section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem oneFactor_holds (C : Calc I) : rule1_constant.HoldsIn I := by
  exact Toolkit.extract C rule1_constant.conditions Toolkit.Statements.onePower Toolkit.Statements.quadratic Toolkit.Statements.constantFactor_scalar (by decide)
    (by simp [Toolkit.Statements.onePower, Toolkit.Statements.linearParts_affine, Defined, Ok, Expr.varList, imp_iff_not_or, or_comm]) Toolkit.constantQuadratic

theorem rule1_constant_real : rule1_constant.Holds .real :=
  oneFactor_holds Calc.real

theorem rule1_constant_complex : rule1_constant.Holds .complex :=
  oneFactor_holds Calc.complex

end

section

open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1212c1Nondeg_weighted [CharZero K] (I : Interp K) :
    WeightedStep I rule1_nondegenerate.conditions rule1_nondegenerate.body rule1_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rule1_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule1_nondegenerate,rule1,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,Cond.Holds] at rel
  have guard := gs rule1_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule1_nondegenerate,rule1,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rule1_nondegenerate,rule1,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule1_nondegenerate,rule1,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rule1_nondegenerate,rule1,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hp,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient) (by decide) (r1212c1Nondeg_weighted _)

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient) (by decide) (r1212c1Nondeg_weighted _)

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section

open OSR OSR.Calculus Filter Topology

def nonzeroC : Cond := .ne (.var "c") (.int 0)

def nonresonance : Cond := .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)

def rule2_nondegenerate : CRule := {Toolkit.lp53RepeatedQuadratic_quadratic with
  id := Toolkit.lp53RepeatedQuadratic_quadratic.id ++ "_nondegenerate"
  conditions := Toolkit.lp53RepeatedQuadratic_quadratic.conditions ++ [nonzeroC, nonresonance]}

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
theorem normalized (c e s : K) (j h : ℤ) (hc : c ≠ 0) :
    e^(2*h-1) * (c*s^2)^(j+h) * (c^h * (2*(j+h):ℤ))⁻¹ =
    (e^(2*h-1)*c^j*(↑(2*(j+h):ℤ):K)⁻¹) * s^(2*(j+h)) := by
  rw [mul_zpow, zpow_add₀ hc]
  rw [show (s^2)^(j+h)=s^(2*(j+h)) by rw [zpow_mul]; norm_num]
  field_simp [zpow_ne_zero h hc]

theorem derivative (c e s : K) (j h : ℤ) (hc : c≠0)
    (hn : (2*(j+h):ℤ)≠0) (hs : s≠0 ∨ (0≤2*h-1 ∧ 0≤j)) :
    HasDerivAt (fun z : K => e^(2*h-1)*(c*z^2)^(j+h)*(c^h*(2*(j+h):ℤ))⁻¹)
      ((e*s)^(2*h-1)*(c*s^2)^j) s := by
  let N := 2*(j+h)
  have dn : (↑N:K)≠0 := by exact_mod_cast hn
  have within : s≠0 ∨ 0≤N := hs.imp_right (fun hs => by dsimp [N]; omega)
  have step := (hasDerivAt_zpow N s within).const_mul (e^(2*h-1)*c^j*(↑N:K)⁻¹)
  simp_rw [normalized c e _ j h hc]
  apply step.congr_deriv
  have split : s^(N-1)=s^(2*h-1)*s^(2*j) := by
    have ex : N-1=(2*h-1)+2*j := by dsimp [N]; ring
    rw [ex]
    rcases hs with nz|⟨hm,hj⟩
    · exact zpow_add₀ nz _ _
    · lift (2*h-1) to ℕ using hm with m em
      have h₂ : 0 ≤ 2*j := by omega
      lift (2*j) to ℕ using h₂ with n en
      simp only [← Int.natCast_add,zpow_natCast,pow_add]
  rw [split, mul_zpow, mul_zpow, show (s^2)^j=s^(2*j) by rw [zpow_mul]; norm_num]
  field_simp [dn]

theorem checked (I : Interp K) :
    AntiderivHoldsUnder I "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result := by
  intro env gs t source
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have disc := gs rule2_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  have affine := gs rule2_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  have odd := gs rule2_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  have cn := gs rule2_nondegenerate.conditions[3] (by exact List.getElem_mem ..)
  have res := gs rule2_nondegenerate.conditions[4] (by exact List.getElem_mem ..)
  simp [rule2_nondegenerate,Toolkit.lp53RepeatedQuadratic_quadratic,nonzeroC,nonresonance,Cond.Holds,Defined,eval,two,neg] at disc affine odd cn res
  obtain ⟨k,hk⟩ := odd
  let h : ℤ := k+1
  have hm : env "m" = (↑(2*h-1):K) := by
    have eq := (I.toInt?_eq _ _).1 hk
    dsimp [h]
    push_cast
    linear_combination 2*eq
  obtain ⟨j,hj⟩ : ∃ j,I.toInt? (env "p")=some j := by
    cases hk : I.toInt? (env "p") with
    | none =>
      have atT := source.self_of_nhds
      simp [rule2_nondegenerate,Toolkit.lp53RepeatedQuadratic_quadratic,Defined,eval,two,hk] at atT
    | some j => exact ⟨j,rfl⟩
  have hp := (I.toInt?_eq _ _).1 hj
  have im : I.toInt? (env "m") = some (2*h-1) := (I.toInt?_eq ..).2 hm
  have half : (env "m"+1)*(2:K)⁻¹=(h:K) := by rw [hm]; push_cast; ring
  have ih : I.toInt? ((env "m"+1)*(2:K)⁻¹)=some h := (I.toInt?_eq ..).2 half
  have ihj : I.toInt? (env "p"+(env "m"+1)*(2:K)⁻¹)=some (j+h) := (I.toInt?_eq ..).2 (by rw [half,hp];push_cast;ring)
  have nr : env "m"+2*env "p"+1=(↑(2*(j+h):ℤ):K) := by rw [hm,hp];push_cast;ring
  have nr0 : (2*(j+h):ℤ)≠0 := by intro z; rw [nr,z] at res;simp at res
  let w := env "b" / (2*env "c")
  have quad (v : K) : env "a"+env "b"*v+env "c"*v^2 = env "c"*(v+w)^2 := by
    dsimp [w]; field_simp [cn];linear_combination -disc
  have lin (v : K) : env "d"+env "e"*v = env "e"*(v+w) := by
    dsimp [w]; field_simp [cn];linear_combination affine
  constructor
  · filter_upwards [source] with v src
    simp [rule2_nondegenerate,Toolkit.lp53RepeatedQuadratic_quadratic,Defined,eval,two,neg,im,hj,ih,ihj,cn,nr,quad,lin] at src ⊢
    refine ⟨⟨fun hm => (src.1 hm).1, fun q => ?_⟩, zpow_ne_zero h cn, ?_⟩
    · by_cases jneg : j<0
      · exact src.2 jneg
      · exact (src.1 (by omega)).2
    · exact_mod_cast (show j+h≠0 by omega)
  · have st := source.self_of_nhds
    simp [rule2_nondegenerate,Toolkit.lp53RepeatedQuadratic_quadratic,Defined,eval,two,neg,im,hj,ih,ihj,cn,nr,quad,lin] at st ⊢
    have hs : t+w≠0 ∨ (0≤2*h-1 ∧ 0≤j) := by
      by_cases hw : t+w=0
      · right
        exact ⟨by by_contra! hh;exact (st.1 (by omega)).2 hw, by by_contra! jj;exact st.2 jj hw⟩
      · exact Or.inl hw
    have H := (derivative (env "c") (env "e") (t+w) j h cn nr0 hs).comp t ((hasDerivAt_id' t).add_const w)
    simpa [Function.comp_def] using H

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := checked .real

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex := checked .complex

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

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

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.1.2 #19 fails over `ℝ` at `a = 0`, `e = 2`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule19_fractional_counterexample_real : ¬rule19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule19 h (by simp [rule19, List.lookup])
    (fun s => if s = "a" then 0 else if s = "e" then 2 else if s = "m" then 1 / 2 else 1)
    (by real_defined [rule19])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule19, h0, h0.ne', pow_pos h0 2])
  real_defined [rule19] at hΦ

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus

/-- `r1212c22` with the condition `c ≠ 0`. -/
def rule22_nondegenerate : CRule :=
  { rule22 with
    id := rule22.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.2 #22: rewriting as another integral. -/
theorem r1212c22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule22_nondegenerate.conditions
      rule22_nondegenerate.body
        rule22_nondegenerate.result
      rule22_nondegenerate.integrals
        rule22_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule22_nondegenerate, rule22, CondF, DefinedF,
    evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x m :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + (-(b ^ 2 * (4 * c)⁻¹)) + c * x ^ 2 *
    (e ^ 2)⁻¹) p :=
    (((((hasDerivAt_id' (d + e * t)).fun_pow 2).const_mul _).mul_const _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (a + (-(b ^ 2 * (4 * c)⁻¹)) + c * (d + e * t) ^ 2 * (e ^ 2)⁻¹) p
      have hw := hbb.self_of_nhds
      rw [show a + b * t + c * t ^ 2 = a + (-(b ^ 2 * (4 * c)⁻¹)) + c * (d + e * t) ^ 2 * (e ^ 2)⁻¹
        by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : a + (-(b ^ 2 * (4 * c)⁻¹)) + c * (d + e * t) ^ 2 * (e ^ 2)⁻¹ = a + b * t + c * t ^ 2 := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hba hbb h1
  generalize P.pow (a + b * t + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  field_simp

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF .real :=
  r1212c22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule22_nondegenerate_fractional_complex : rule22_nondegenerate.HoldsF .complex
  :=
  r1212c22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #1 with `c = 0`: the quadratic is the constant `a`. -/
theorem oneFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule1_constant.conditions
      rule1_constant.body rule1_constant.result
      rule1_constant.integrals := by
  intro env hcs t hF
  simp [rule1_constant, Toolkit.Statements.onePower, Toolkit.Statements.constantFactor_scalar,
    Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, CondF, DefinedF, evalF, recEnv]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨h0, -, rfl⟩ := hcs
  obtain rfl : b = 0 := by simpa using h0
  simp only [zero_mul, add_zero] at hF ⊢
  refine ⟨hF.1, fun Φ hΦ => ⟨hF.2.self_of_nhds, ?_⟩⟩
  simpa only [mul_comm] using hΦ.const_mul (P.pow a p)

theorem rule1_constant_fractional_real : rule1_constant.HoldsF .real :=
  oneFactor_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule1_constant_fractional_complex : rule1_constant.HoldsF .complex :=
  oneFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #1: the quadratic has discriminant `0`, and `p` is an integer. -/
theorem perfectSquare_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, recEnv, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  obtain ⟨h, hp, he, hm, ha, hb, hc, hp0⟩ := hcs
  obtain ⟨k, rfl⟩ := eq_intCast hp
  obtain ⟨hD, hQ⟩ := hF
  have hL := fun x hx => Toolkit.perfectSquare_pow K k h hc x hx
  have hck := zpow_ne_zero k hc
  refine ⟨⟨hD, hQ.mono fun x hx => (hL x hx).1⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simpa [K.pow_int] using And.intro (K.int_defined c k hc) (Or.inl hck)
  · rw [(hL t hQ.self_of_nhds).2]
    exact (hΦ.const_mul _).congr_deriv (by ring)

theorem rule1_fractional_real : rule1.HoldsF .real :=
  perfectSquare_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  perfectSquare_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #2 at `c ≠ 0`: a repeated quadratic and the linear factor with the same root. -/
theorem fixed_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body rule2_nondegenerate.result := by
  intro env hcs t hF
  simp [rule2_nondegenerate, nonzeroC,
    nonresonance, Toolkit.lp53RepeatedQuadratic_quadratic, CondF,
    DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, hm, hc, hr⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := eq_intCast hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain rfl : m = ((2 * n + 1 : ℤ) : 𝕜) := by
    push_cast
    field_simp at hn
    linear_combination hn
  have hk : (((2 * n + 1 : ℤ) : 𝕜) + 1) * 2⁻¹ = ((n + 1 : ℤ) : 𝕜) := by
    push_cast
    field_simp
    ring
  rw [hk]
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQ0 := hQ.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c ((n + 1 : ℤ) : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨⟨⟨K.int_defined _ _ he, hQ.mono fun x hx => K.defined_add_int _ hx⟩,
    K.int_defined _ _ hc, Or.inl ⟨hcn, hr⟩⟩, ?_⟩
  have h := ((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2)
    (K.defined_add_int (n + 1) hQ0) (hasDerivAt_trinomial a b c t)).const_mul
      (P.pow e ((2 * n + 1 : ℤ) : 𝕜))).mul_const
    (P.pow c ((n + 1 : ℤ) : 𝕜) * (((2 * n + 1 : ℤ) : 𝕜) + 2 * p + 1))⁻¹
  convert h using 1
  obtain ⟨y, hy⟩ : ∃ y, y = b / (2 * c) + t := ⟨_, rfl⟩
  have hDy : d + e * t = e * y := by
    rw [hy]
    field_simp
    linear_combination h1
  have hQy : a + b * t + c * t ^ 2 = c * y ^ 2 := by
    rw [hy]
    field_simp
    linear_combination -h0
  have hqy : b + 2 * c * t = 2 * c * y := by
    rw [hy]
    field_simp
  have hy0 : y ≠ 0 := right_ne_zero_of_mul (hDy ▸ hD0)
  have hys : (y ^ 2) ^ (n + 1) = y ^ (2 * n + 1) * y := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add_one₀ hy0]
    congr 1
    push_cast
    ring
  rw [K.pow_add_int _ _ _ hQn]
  simp only [K.pow_int] at hcn ⊢
  rw [hDy, hqy, hQy, mul_zpow, mul_zpow, hys]
  have hp : p + ((n + 1 : ℤ) : 𝕜) = (((2 * n + 1 : ℤ) : 𝕜) + 2 * p + 1) / 2 := by
    push_cast
    ring
  rw [hp]
  generalize ((2 * n + 1 : ℤ) : 𝕜) + 2 * p + 1 = R at hr ⊢
  generalize P.pow (c * y ^ 2) p = W
  generalize c ^ (n + 1) = C at hcn ⊢
  generalize e ^ (2 * n + 1) = E
  generalize y ^ (2 * n + 1) = Y
  field_simp

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  fixed_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  fixed_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Lowering the exponent of the quadratic, keeping the linear factor. -/
theorem r1212c13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body
      rule13.result rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hb, he, h1⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul (-(d * p * (b ^ 2 + -(4 * a * c)) * (b * e * (m + 2 * p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 2 * p + 1)) (mul_ne_zero he h1)
  generalize (e * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := b * e * (m + 2 * p + 1))
    (mul_ne_zero (mul_ne_zero (hb) (he)) (h1))
  generalize (b * e * (m + 2 * p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  have hb' := mul_inv_cancel₀ hb
  clear * - hk0 hk1 hDi hQi h0 hb he h1 hb'
  have hh : p * (2 * c * d + -(b * e)) = 0 := mul_eq_zero.2 h0
  have hkk : k0 = b * k1 := mul_left_cancel₀ (mul_ne_zero he h1) (by linear_combination hk0 - hk1)
  linear_combination -(U * W * (d + e * t) * ((m + 1) * e * Di + p * (b + 2 * c * t) * Qi)) * hkk -
    k1 * U * W * b * e * (m + 1) * hDi - 4 * c * d * p * k1 * U * W * hQi +
    (k1 * U * W * Qi * t * (b + 2 * c * t) - 2 * k1 * U * W) * hh - U * W * hk1

theorem rule13_fractional_real : rule13.HoldsF .real :=
  r1212c13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  r1212c13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Raising the exponent of the quadratic, keeping the linear factor. -/
theorem r1212c15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body
      rule15.result rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hc, hp, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have he : e ≠ 0 := by
    rintro rfl
    have hd0 : d = 0 := by
      have h1 : (2 * c) * d = 0 := by linear_combination h0
      exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero hc)
    exact hDn (by rw [hd0]; ring)
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (2 * c * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (-(2 * c * e * (m + 2 * p + 3) * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero (he) (hp)) (hd))
  generalize (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rule15_fractional_real : rule15.HoldsF .real :=
  r1212c15_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  r1212c15_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_2_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_1_2.rule1_complex : OSR.Rubi.S1_2_1_2.rule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_2.rule1_nondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S1_2_1_2.rule1, OSR.Rubi.S1_2_1_2.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule1])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_1_2.rule1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule1])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_2.rule1_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_2.rule1_real : OSR.Rubi.S1_2_1_2.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_2.rule1_nondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S1_2_1_2.rule1, OSR.Rubi.S1_2_1_2.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule1])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_1_2.rule1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule1])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_2.rule1_nondegenerate_real

theorem OSR.Rubi.S1_2_1_2.rule17_real : OSR.Rubi.S1_2_1_2.rule17.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_2.listRule62_nondegenerate) rfl [(.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.rule17, OSR.Rubi.S1_2_1_2.listRule62_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule17])
      have h1 := h (.gt (.int 0) (.app2 .mul (.var "c") (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))) (by simp [OSR.Rubi.S1_2_1_2.rule17])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule17])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule17])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule17])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_2.listRule62_nondegenerate_real

theorem OSR.Rubi.S1_2_1_2.rule18_real : OSR.Rubi.S1_2_1_2.rule18.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_2.listRule63_nondegenerate) rfl [(.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.rule18, OSR.Rubi.S1_2_1_2.listRule63_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule18])
      have h1 := h (.gt (.int 0) (.app2 .mul (.var "c") (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))) (by simp [OSR.Rubi.S1_2_1_2.rule18])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule18])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule18])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.rule18])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_2.listRule63_nondegenerate_real

theorem OSR.Rubi.S1_2_1_2.rule22_fractional_complex : OSR.Rubi.S1_2_1_2.rule22.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.rule22_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.rule22, OSR.Rubi.S1_2_1_2.rule22_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.rule22_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.rule22_fractional_real : OSR.Rubi.S1_2_1_2.rule22.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.rule22_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.rule22, OSR.Rubi.S1_2_1_2.rule22_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.rule22_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule67_fractional_complex : OSR.Rubi.S1_2_1_2.listRule67.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.rule22_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule67, OSR.Rubi.S1_2_1_2.rule22_nondegenerate, OSR.Rubi.S1_2_1_2.rule22]) (by simp)
    OSR.Rubi.S1_2_1_2.rule22_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule67_fractional_real : OSR.Rubi.S1_2_1_2.listRule67.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.rule22_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule67, OSR.Rubi.S1_2_1_2.rule22_nondegenerate, OSR.Rubi.S1_2_1_2.rule22]) (by simp)
    OSR.Rubi.S1_2_1_2.rule22_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule67_real : OSR.Rubi.S1_2_1_2.listRule67.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_2.listRule67_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule67, OSR.Rubi.S1_2_1_2.listRule67_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule67_nondegenerate_real

theorem OSR.Rubi.S1_2_1_2.listRule67_complex : OSR.Rubi.S1_2_1_2.listRule67.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_2.listRule67_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule67, OSR.Rubi.S1_2_1_2.listRule67_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule67_nondegenerate_complex

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule25_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq, ha, hd, hc1, hd0, he, -, -, hc0, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow.ne_zero _ _ h1
  have e1 : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hq
  rw [e1] at h2 ⊢
  have h4 : (P.powDefined ((d + e * x) * (a * d⁻¹ + c * e⁻¹ * x)) p ↔
        P.powDefined (d + e * x) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p) ∧
      (P.powDefined ((d + e * x) * (a * d⁻¹ + c * e⁻¹ * x)) p →
        P.pow ((d + e * x) * (a * d⁻¹ + c * e⁻¹ * x)) p =
          P.pow (d + e * x) p * P.pow (a * d⁻¹ + c * e⁻¹ * x) p) := by
    by_cases hp : ∃ n : ℤ, p = n
    · obtain ⟨n, rfl⟩ := hp
      have h5 := L.pow.ne_zero _ _ h2
      obtain ⟨h6, h7⟩ := mul_ne_zero_iff.1 h5
      have p1 := L.int_pow (e := (n : 𝕜)) n h5 rfl rfl
      have p2 := L.int_pow (e := (n : 𝕜)) n h6 rfl rfl
      have p3 := L.int_pow (e := (n : 𝕜)) n h7 rfl rfl
      exact ⟨⟨fun _ => ⟨p2.1, p3.1⟩, fun _ => p1.1⟩, fun _ => by rw [p1.2, p2.2, p3.2, mul_zpow]⟩
    · replace ha := ha.resolve_left hp
      replace hd := hd.resolve_left hp
      replace hc1 := hc1.resolve_left hp
      have hl : I.lt 0 (-c * (e * e)⁻¹) :=
        L.lt_mul _ _ (L.lt_neg _ hc1) (L.lt_inv _ (L.mul_self_pos e he))
      have ha0 := (L.root_of_pos _ ha).2
      have hS : I.lt 0 (a * d⁻¹ * (1 + -c * (e * e)⁻¹ * (d * (d * a⁻¹)))) :=
        L.lt_mul _ _ (L.lt_mul _ _ ha (L.lt_inv _ hd)) (L.one_add_pos _
          (L.lt_mul _ _ hl (L.lt_mul _ _ hd (L.lt_mul _ _ hd (L.lt_inv _ ha)))))
      have h2p : I.lt 0 (2 : 𝕜)⁻¹ := L.lt_inv _ (L.lt_ofNat 2)
      have hl0 := (L.root_of_pos _ hl).2
      refine L.conj _ _ _ _ p (.inr ⟨L.lt_mul _ _ (L.lt_mul _ _ hS h2p) (L.lt_inv _ hl),
        L.lt_mul _ _ hS h2p⟩) ?_
      field_simp
      ring
  have h5 := h4.1.1 h2
  have p1 := L.alg.add (d + e * x) m p h1 h5.1
  refine ⟨⟨p1.1, ⟨hd0, he⟩, h5.2⟩, ?_⟩
  rw [h4.2 h2, p1.2]
  ring

theorem rule25_fractional_real : rule25.HoldsF .real := rule25_linear LnLaws.real

end

end OSR.Rubi.S1_2_1_2

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi.S1_2_1_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- Lowering the exponent of the quadratic. -/
theorem r1212c12_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  intro env hcs t hF
  simp only [rule12, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    at hcs
  simp [rule12, CondF, DefinedF, evalF, recEnv, -mul_eq_zero] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hm, hd, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  have hk := mul_ne_zero he hm1
  have hk' := mul_ne_zero (mul_ne_zero hd he) hm1
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 1))⁻¹)).add
    (hΦ.const_mul (-(b * p * (d * e * (m + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 1)) (mul_ne_zero (he) (hm1))
  generalize (e * (m + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := d * e * (m + 1)) (mul_ne_zero (mul_ne_zero (hd) (he)) (hm1))
  generalize (d * e * (m + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  have hk : k0 = d * k1 := by linear_combination (d * k1) * hk0 - k0 * hk1
  clear * - hk0 hk1 hDi hQi h0 hk
  grind

theorem rule12_fractional_real : rule12.HoldsF .real :=
  r1212c12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  r1212c12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_2_1_2
