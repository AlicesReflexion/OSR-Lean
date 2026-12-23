module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_1.Stated
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_4_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.TrinomialPrimitive
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_1

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.release4173_1_1_1_1_r4` in the extension, for any power reading. -/
theorem r1111c4_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) :
    FractionalPower.AntiderivRecHoldsF I P "x" rule4.conditions rule4.body
      rule4.result rule4.integrals := by
  intro env hcs t hF
  simp [rule4, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨rfl, rfl⟩ := hcs
  simp only [zero_add] at *
  exact ⟨hF, fun Φ h1 => h1⟩

theorem rule4_fractional_real : rule4.HoldsF .real :=
  r1111c4_holds Interp.real FractionalPower.PowerExt.real

theorem rule4_fractional_complex : rule4.HoldsF .complex :=
  r1111c4_holds Interp.complex FractionalPower.PowerExt.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.CondF _root_.OSR.FractionalPower.DefinedF _root_.OSR.FractionalPower.evalF _root_.OSR.FractionalPower.PowerExt.real _root_.OSR.FractionalPower.PowerExt.complex _root_.OSR.Interp.real
  _root_.OSR.Interp.complex Function.update _root_.OSR.Toolkit.Statements.trinomialWeight_coeff _root_.OSR.Toolkit.Statements.trinomialWeight_weight
  _root_.OSR.Toolkit.Statements.trinomial _root_.OSR.Toolkit.Statements.xn _root_.OSR.Toolkit.Statements.total _root_.OSR.Rubi.S1_2_1_2.rule1

/-- Release 1.1.1.1 #26: at `n = 2`, `p = 1/4`, all other constants `1` and `x = -1` the integrand
is defined, but the integral contains `x^(1/2)`. -/
theorem rule26_fractional_counterexample_real : ¬rule26.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "p" then 1/4 else if s = "n" then 2 else 1
  have hcs : ∀ c ∈ rule26.conditions, FractionalPower.CondF Interp.real FractionalPower.PowerExt.real env c := by
    simp [rule26, env]
    exact fun k hk => S1.not_int 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), FractionalPower.DefinedF Interp.real FractionalPower.PowerExt.real (Function.update env "x" v)
      rule26.body := by
    simp [rule26, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      hne.mono fun x hx => Or.inl (sq_pos_of_ne_zero hx)⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule26, env] at hI
  exact hI.elim (by norm_num) (S1.not_int (1) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rule26_fractional_counterexample_complex : ¬rule26.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "p" then 1/4 else if s = "n" then 2 else 1
  have hcs : ∀ c ∈ rule26.conditions, FractionalPower.CondF Interp.complex FractionalPower.PowerExt.complex
      env c := by
    simp [rule26, env]
    exact fun k hk => S1.not_int 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), FractionalPower.DefinedF Interp.complex FractionalPower.PowerExt.complex (Function.update env "x" v)
      rule26.body := by
    simp [rule26, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      complex_sq.mono fun x hx => Or.inl hx⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule26, env] at hI
  exact hI.elim S1.neg_one_notMem (S1.not_int (1) 2 (by norm_num) (by norm_num))

end

section
open OSR OSR.Calculus Filter Topology

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule15_counterexample_real : ¬ rule15.Holds .real := by
  intro valid
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have src : ∀ᶠ z : ℝ in 𝓝 (-1), Defined Interp.real (Function.update (fun _ => 1) "x" z) rule15.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℝ)≠0 by norm_num)] with z hz
    norm_num [rule15,Defined,eval,Interp.real,im,hz]
  have bad := (valid (fun _ => 1) (by simp [rule15, Cond.Holds, Defined, eval, Interp.real]) (-1) src).1.self_of_nhds
  norm_num [rule15,Defined,eval,Interp.real] at bad

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- A nonzero strict derivative takes neighbourhoods onto neighbourhoods. -/
theorem cut_of_open_argument {f : ℂ → ℂ} {f' t : ℂ} (h : HasStrictDerivAt f f' t)
    (nz : f' ≠ 0) (neg : (f t).re < 0) (real : (f t).im = 0) :
    ¬ ContinuousAt (fun z => Complex.log (f z)) t := by
  intro hc
  apply CalculusAudit.log_cut_discontinuous neg real
  change Tendsto Complex.log (𝓝 (f t)) _
  rw [← h.map_nhds_eq nz]
  exact (Filter.tendsto_map'_iff).2 hc

end

section
open OSR OSR.Calculus Filter Topology

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule15_counterexample_complex : ¬ rule15.Holds .complex := by
  intro valid
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have src : ∀ᶠ z : ℂ in 𝓝 (-1), Defined Interp.complex (Function.update (fun _ => 1) "x" z) rule15.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℂ)≠0 by norm_num)] with z hz
    norm_num [rule15,Defined,eval,Interp.complex,im,hz]
  have cont := ((valid (fun _ => 1) (by simp [rule15, Cond.Holds, Defined, eval, Interp.complex]) (-1) src).2).continuousAt
  have bad := cut_of_open_argument (hasStrictDerivAt_id (-1:ℂ)) one_ne_zero (by norm_num) (by norm_num)
  apply bad
  simpa [rule15,eval,Interp.complex] using cont

end

section
open OSR OSR.Calculus Filter Topology

def rule23_nondegenerate : CRule := {rule23 with
  id := rule23.id++"_nondegenerate"
  conditions := [.ne (.var "m") (.int (-1))]++[.ne (.var "b") (.int 0)]}

theorem scaledAffine_proof {K : Type} [NontriviallyNormedField K]  (I : Interp K) :
    AntiderivHoldsUnder I "x" rule23_nondegenerate.conditions rule23_nondegenerate.body rule23_nondegenerate.result := by
  intro env guards t source
  have b0 : env "b"≠0 := by
    have H := (guards (.ne (.var "b") (.int 0)) (by simp [rule23_nondegenerate,rule23])).2.2
    simpa [eval] using H
  have pm : env "m"≠ -1 := by
    have H := (guards (.ne (.var "m") (.int (-1))) (by simp [rule23_nondegenerate,rule23])).2.2
    simpa [eval] using H
  have m1 : env "m"+1 ≠0 := by intro h;apply pm;linear_combination h
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hk : I.toInt? (env "m") with _|k
  · have H := source.self_of_nhds
    simp [rule23_nondegenerate,rule23,Defined,eval,hk] at H
  have km := (I.toInt?_eq _ _).1 hk
  have k1 : I.toInt? (env "m"+1)=some (k+1) := (I.toInt?_eq _ _).2 (by rw [km];push_cast;ring)
  let U (z:K) := env "a"+env "b"*z
  let D := env "b"*(env "m"+1)
  have dn : D≠0 := mul_ne_zero b0 m1
  have hd (z:K) (h : Defined I (Function.update env "x" z) rule23.body) : k<0 → U z≠0 := by
    simpa [rule23,Defined,eval,hk,U] using h
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have nn (h:k+1<0) := hd z hz (by omega)
    simp [rule23_nondegenerate,rule23,Defined,eval,im,k1,b0,m1]
    exact nn
  · have ht : U t≠0 ∨ 0≤k+1 := by
      by_cases h : k+1<0
      · exact Or.inl (hd t source.self_of_nhds (by omega))
      · exact Or.inr (by omega)
    have du : HasDerivAt U (env "b") t := by simpa [U] using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have der := (((hasDerivAt_zpow (k+1) (U t) ht).comp t du).const_mul (env "c")).mul_const D⁻¹
    simp [rule23_nondegenerate,rule23,eval,k1,im,hk,-mul_inv_rev]
    apply der.congr_deriv
    rw [add_sub_cancel_right]
    push_cast
    dsimp only [D,U]
    rw [←km]
    field_simp

theorem rule23_nondegenerate_real : rule23_nondegenerate.Holds .real := scaledAffine_proof Interp.real

theorem rule23_nondegenerate_complex : rule23_nondegenerate.Holds .complex := scaledAffine_proof Interp.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The power interpreter covers integer m. This checks the unchanged source
AST in the supported fragment, including t=0 when its powers are defined. -/
theorem scaled (I : Interp K) : AntiderivHoldsUnder I "x"
    rule16.conditions rule16.body rule16.result := by
  intro env guards t source
  have hm : env "m" ≠ -1 := by
    have H := (guards (.ne (.var "m") (.int (-1))) (by simp [rule16])).2.2
    simpa [eval] using H
  rcases hk : I.toInt? (env "m") with _|k
  · have H := source.self_of_nhds
    simp [rule16,Defined,eval,hk] at H
  have hmk := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m"+1)=some (k+1) := (I.toInt?_eq _ _).2 (by rw [hmk];push_cast;ring)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "m"+1 ≠0 := by intro h;apply hm;linear_combination h
  have da (z:K) (hs : Defined I (Function.update env "x" z) rule16.body) : k<0 → z≠0 := by
    simpa [rule16,Defined,eval,hk] using hs
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hs
    simpa [rule16,Defined,eval,hk1,im,nz] using (show k+1<0 → z≠0 from fun h => da z hs (by omega))
  · have ht : t ≠0 ∨ 0≤k+1 := by
      by_cases h : k+1<0
      · exact Or.inl (da t source.self_of_nhds (by omega))
      · exact Or.inr (by omega)
    have D := ((hasDerivAt_zpow (k+1) t ht).const_mul (env "a")).mul_const (env "m"+1)⁻¹
    simp [rule16,eval,hk,hk1,im]
    apply D.congr_deriv
    rw [add_sub_cancel_right]
    push_cast
    rw [←hmk]
    field_simp

theorem rule16_real : rule16.Holds .real := scaled Interp.real

theorem rule16_complex : rule16.Holds .complex := scaled Interp.complex

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem r1111c2_weighted (I : Interp K) :
    WeightedStep I rule2.conditions rule2.body rule2.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rule2.conditions[0]) (by exact List.getElem_mem ..)
  project [rule2,Cond.Holds,Defined,eval] at zero
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p") <;>
    project [rule2, weightedEnv, Defined, eval, hn, hp, zero] at source ⊢
  all_goals tauto

theorem rule2_real : rule2.Holds .real := single (r1111c2_weighted _)

theorem rule2_complex : rule2.Holds .complex := single (r1111c2_weighted _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem r1111c3_weighted (I : Interp K) :
    WeightedStep I rule3.conditions rule3.body rule3.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rule3.conditions[0]) (by exact List.getElem_mem ..)
  project [rule3,Cond.Holds,Defined,eval] at zero
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p") <;>
    project [rule3, weightedEnv, Defined, eval, hn, hp, zero] at source ⊢
  all_goals tauto

theorem rule3_real : rule3.Holds .real := single (r1111c3_weighted _)

theorem rule3_complex : rule3.Holds .complex := single (r1111c3_weighted _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem r1111c4_weighted (I : Interp K) :
    WeightedStep I rule4.conditions rule4.body rule4.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rule4.conditions[1]) (by exact List.getElem_mem ..)
  project [rule4,Cond.Holds,Defined,eval] at zero
  have twice := gs (rule4.conditions[0]) (by exact List.getElem_mem ..)
  project [rule4,Cond.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [rule4, weightedEnv, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto

theorem rule4_real : rule4.Holds .real := single (r1111c4_weighted _)

theorem rule4_complex : rule4.Holds .complex := single (r1111c4_weighted _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem r1111c5_weighted (I : Interp K) :
    WeightedStep I rule5.conditions rule5.body rule5.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rule5.conditions[1]) (by exact List.getElem_mem ..)
  project [rule5,Cond.Holds,Defined,eval] at zero
  have twice := gs (rule5.conditions[0]) (by exact List.getElem_mem ..)
  project [rule5,Cond.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [rule5, weightedEnv, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto

theorem rule5_real : rule5.Holds .real := single (r1111c5_weighted _)

theorem rule5_complex : rule5.Holds .complex := single (r1111c5_weighted _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem r1111c6_weighted (I : Interp K) :
    WeightedStep I rule6.conditions rule6.body rule6.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rule6.conditions[1]) (by exact List.getElem_mem ..)
  project [rule6,Cond.Holds,Defined,eval] at zero
  have twice := gs (rule6.conditions[0]) (by exact List.getElem_mem ..)
  project [rule6,Cond.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [rule6, weightedEnv, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto

theorem rule6_real : rule6.Holds .real := single (r1111c6_weighted _)

theorem rule6_complex : rule6.Holds .complex := single (r1111c6_weighted _)

/-- A nonzero d is necessary for the printed source multiplier to be defined,
even if its outer exponent is zero. -/
theorem r141c56_necessary (I : Interp K) (env : String → K) (hd : env "d" = 0) :
    ¬Defined I env S1_4_1.rule56.result := by
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  simp [S1_4_1.rule56, Defined, eval, im, hd]

/-- At p=1/2, a=0, b=c=d=e=n=1 and x=-2, both printed
square-root arguments are negative, while the source ratio stays positive
on an open neighbourhood. This uses the ordinary partial real square root. -/
theorem r141c57_native_half :
    (∀ x ∈ Set.Ioo (-3:ℝ) (-1), 0 < x/(1+x)) ∧
    ((-2:ℝ)/(1+(-2))=2) ∧ ¬∃ u v : ℝ, u^2 = -2 ∧ v^2 = -1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro x hx
    exact div_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2])
  · rintro ⟨u,v,hu,_⟩
    nlinarith [sq_nonneg u]

end

section
open OSR OSR.Calculus

def rule9_nondegenerate : CRule := {rule9 with
  id := rule9.id ++ "_nondegenerate", conditions := [.int (.var "m")] ++ [.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))]}

def rule14_nondegenerate : CRule := {rule14 with
  id := rule14.id ++ "_nondegenerate", conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.var "c")) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "d"))) (.int (0)), .int (.var "m"), .int (.var "mm"), .eq (.app2 .add (.var "m") (.var "mm")) (.int (0))] ++ [.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem r1111c9Nondeg_weighted (I : Interp K) :
    WeightedStep I rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff0 := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have guard := gs rule9_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule9_nondegenerate,rule9,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff0,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rule9_nondegenerate,rule9,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff0,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule9_nondegenerate,rule9,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff0,hm,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have summp : I.toInt? ((env "m")+(env "p"))=some (jm+jp) := (I.toInt?_eq _ _).2 (by rw [vm,vp];push_cast;ring)
  project [rule9_nondegenerate,rule9,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff0,hm,hp,summp] at source ⊢
  have branch : env "a"≠0 ∨ jm=0 := by
    rcases guard with h|h
    · exact Or.inl h
    · right
      exact_mod_cast (show (jm:K)=0 by rw [←vm,h])
  obtain ⟨neg,nz,shift,val⟩ := transfer (env "a") z jm jp branch (by grind) (by intro h; exact mul_ne_zero (by grind) (by grind))
  grind

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := _root_.OSR.Lp47AlgebraWeighted.scaled (C:=_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff0) (by decide) (r1111c9Nondeg_weighted _)

theorem rule9_nondegenerate_complex : rule9_nondegenerate.Holds .complex := _root_.OSR.Lp47AlgebraWeighted.scaled (C:=_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff0) (by decide) (r1111c9Nondeg_weighted _)

theorem r1111c14Nondeg_weighted (I : Interp K) :
    WeightedStep I rule14_nondegenerate.conditions rule14_nondegenerate.body rule14_nondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have doubled := gs rule14_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule14_nondegenerate,rule14,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at doubled
  have rel := gs rule14_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule14_nondegenerate,rule14,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at rel
  have negated := gs rule14_nondegenerate.conditions[4] (by exact List.getElem_mem ..)
  project [rule14_nondegenerate,rule14,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at negated
  have guard := gs rule14_nondegenerate.conditions[5] (by exact List.getElem_mem ..)
  project [rule14_nondegenerate,rule14,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at guard
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule14_nondegenerate,rule14,weightedEnv,Defined,eval,im,i2,i1,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rule14_nondegenerate,rule14,weightedEnv,Defined,eval,im,i2,i1,hn,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule14_nondegenerate,rule14,weightedEnv,Defined,eval,im,i2,i1,hn,hm,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dbl : I.toInt? (env "n2")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [doubled,vn];push_cast;ring)
  have vn2 : I.toInt? (env "mm")=some (-jm) := (I.toInt?_eq _ _).2 (by push_cast; rw [←vm]; linear_combination negated)
  have dblm : I.toInt? (2*env "m")=some (2*jm) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  project [rule14_nondegenerate,rule14,weightedEnv,Defined,eval,im,i2,i1,hn,hm,hp,dbl,vn2,dblm] at source ⊢
  have branch : env "a"≠0 ∨ jm=0 := by
    rcases guard with h|h
    · exact Or.inl h
    · right
      exact_mod_cast (show (jm:K)=0 by rw [←vm,h])
  rw [twice z jn] at source ⊢
  have fac := inner_factor (env "a") (env "b") (env "c") (env "d") (z^jn)
  obtain ⟨neg,nz,dom,val⟩ := inner_power (env "a") (env "c") (env "a"+env "b"*z^jn) (env "a"+ -(env "b"*z^jn)) (env "c"+env "d"*(z^jn)^2) jm branch (fun ha=> fac ha rel) (by grind) (by grind)
  simp only [zpow_neg] at val
  have middle : env "v" * ((env "a"+env "b"*z^jn)^jm)⁻¹ * (env "c"+env "d"*(z^jn)^2)^jm =
      env "v"* (env "c")^jm *((env "a")^(2*jm))⁻¹ * (env "a"+ -(env "b"*z^jn))^jm := by
    linear_combination (env "v")*val
  have inner_ne (h : jp<0) :
      env "v"* (env "c")^jm *((env "a")^(2*jm))⁻¹ * (env "a"+ -(env "b"*z^jn))^jm ≠ 0 := by
    rw [←middle]
    obtain ⟨⟨hv,ha⟩,hq⟩ := source.2 h
    exact mul_ne_zero (mul_ne_zero hv (inv_ne_zero ha)) hq
  simp only [ne_eq,mul_eq_zero,not_or,inv_eq_zero] at inner_ne
  rw [middle]
  grind

theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real := single (r1111c14Nondeg_weighted _)

theorem rule14_nondegenerate_complex : rule14_nondegenerate.Holds .complex := single (r1111c14Nondeg_weighted _)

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem scaledFlat_holds (C : Calc I) : rule23_constant.HoldsIn I := by
  show AntiderivHoldsUnder I "x" rule23_constant.conditions rule23_constant.body rule23_constant.result
  refine antideriv_open C _ _ ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [rule23_constant])
  norm_num [Cond.Holds, Defined, eval] at hb
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rule23_constant, Toolkit.Statements.linearParts_affine, Defined, eval, hm] at h
  norm_num [rule23_constant, Toolkit.Statements.linearParts_affine, Defined, eval, hm, hb] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rule23_constant, Toolkit.Statements.linearParts_affine, Toolkit.Statements.constantPower, Defined, Ok, d, eval, Expr.varList, hm, hb]
  all_goals grind -ring

theorem rule23_constant_real : rule23_constant.Holds .real :=
  scaledFlat_holds Calc.real

theorem rule23_constant_complex : rule23_constant.Holds .complex :=
  scaledFlat_holds Calc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem ax : ("a" : String) ≠ "x" := by decide

/-- `∫ a = a x` in any interpretation. -/
theorem constant_holds (I : Interp 𝕜) : AntiderivHolds I "x" rule30.body rule30.result := by
  intro env t _
  simp only [rule30, Defined, eval, Function.update_self, Function.update_apply, ax, ite_false,
    and_self, Filter.eventually_true, true_and]
  exact ((hasDerivAt_id' t).const_mul (env "a")).congr_deriv (mul_one _)

theorem rule30_real : rule30.Holds .real :=
  antiderivHoldsUnder_nil.2 (constant_holds Interp.real)

theorem rule30_complex : rule30.Holds .complex :=
  antiderivHoldsUnder_nil.2 (constant_holds Interp.complex)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- A zero constant term drops out of the binomial. -/
theorem r1111c2_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result
      rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  simp only [hcs, zero_add] at *
  exact ⟨hF, fun Φ h => h⟩

theorem rule2_fractional_real : rule2.HoldsF .real :=
  r1111c2_holdsF Interp.real PowerExt.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  r1111c2_holdsF Interp.complex PowerExt.complex

/-- A zero coefficient leaves a power of the constant term. -/
theorem r1111c3_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result
      rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  simp only [hcs, zero_mul, add_zero] at *
  exact ⟨hF.2.self_of_nhds, fun Φ h => h⟩

theorem rule3_fractional_real : rule3.HoldsF .real :=
  r1111c3_holdsF Interp.real PowerExt.real

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  r1111c3_holdsF Interp.complex PowerExt.complex

/-- A zero middle coefficient turns the trinomial into a binomial in `x ^ (2 n)`. -/
theorem r1111c5_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  obtain ⟨hj, hb⟩ := hcs
  simp only [hj, hb, zero_mul, add_zero] at *
  exact ⟨⟨hF.1.2, hF.2⟩, fun Φ h => h⟩

theorem rule5_fractional_real : rule5.HoldsF .real :=
  r1111c5_holdsF Interp.real PowerExt.real

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  r1111c5_holdsF Interp.complex PowerExt.complex

/-- A zero leading coefficient turns the trinomial into a binomial in `x ^ n`. -/
theorem r1111c6_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result
      rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  obtain ⟨hj, hc⟩ := hcs
  simp only [hj, hc, zero_mul, add_zero] at *
  exact ⟨⟨hF.1.1, hF.2⟩, fun Φ h => h⟩

theorem rule6_fractional_real : rule6.HoldsF .real :=
  r1111c6_holdsF Interp.real PowerExt.real

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  r1111c6_holdsF Interp.complex PowerExt.complex

/-- An integer power of `x` is absorbed by the power of `a x`, for every exponent `p`. -/
theorem r1111c9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  intro env hcs t hF
  have hm := hcs (.int (.var "m")) (by simp [rule9_nondegenerate, rule9])
  obtain ⟨-, k, hk⟩ := hm
  replace hk : env "m" = k := (I.toInt?_eq _ _).1 hk
  simp [rule9_nondegenerate, rule9, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "m" = m, env "p" = p, env "u" = u at *
  subst hk
  obtain ⟨hX, hA⟩ := hF
  have hat := K.ne_zero _ _ hA.self_of_nhds
  have ha : a ≠ 0 := left_ne_zero_of_mul hat
  have ht : t ≠ 0 := right_ne_zero_of_mul hat
  refine ⟨hA.mono fun v hv => K.defined_of_eq k hv (add_comm _ _), fun Φ hΦ =>
    ⟨⟨K.int_defined a k ha, Or.inl ?_⟩, ?_⟩⟩
  · rw [K.pow_int]; exact zpow_ne_zero k ha
  convert hΦ.const_mul (P.pow (P.pow a k) (-1)) using 1
  rw [K.pow_neg_one, K.pow_int, K.pow_int, K.pow_eq k hat (add_comm (k : 𝕜) p), mul_zpow]
  have hak := zpow_ne_zero k ha
  field_simp

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  r1111c9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  r1111c9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- The power rule with a constant factor. -/
theorem scaledPower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule16.conditions rule16.body
      rule16.result := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "m" = m at *
  have hm : m + 1 ≠ 0 := fun h => hcs (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl hm⟩, ?_⟩
  convert ((K.hasDerivAt_var1 (K.defined_add_one hF.self_of_nhds)).const_mul a).mul_const
    (P.pow (m + 1) (-1)) using 1
  rw [K.pow_neg_one, add_sub_cancel_right]
  field_simp

theorem rule16_fractional_real : rule16.HoldsF .real :=
  scaledPower_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  scaledPower_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- The power rule for an affine base of nonzero slope. -/
theorem scaledAffineNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
      rule23_nondegenerate.result := by
  intro env hcs t hF
  simp [rule23_nondegenerate, rule23, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  obtain ⟨hm', hb⟩ := hcs
  have hm : m + 1 ≠ 0 := fun h => hm' (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hb, hm⟩⟩, ?_⟩
  convert ((K.hasDerivAt_affine1 (K.defined_add_one hF.self_of_nhds)).const_mul c).mul_const
    (P.pow (b * (m + 1)) (-1)) using 1
  rw [K.pow_neg_one, add_sub_cancel_right]
  field_simp

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
  scaledAffineNondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
  scaledAffineNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- With zero slope the base is constant, and so is its power. -/
theorem scaledFlat_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivHoldsUnderF I P "x" rule23_constant.conditions rule23_constant.body rule23_constant.result := by
  intro env hcs t hF
  simp [rule23_constant, Toolkit.Statements.constantPower, Toolkit.Statements.linearParts_affine, CondF,
    DefinedF, evalF] at hcs hF ⊢
  obtain ⟨-, hb⟩ := hcs
  simp only [hb, zero_mul, add_zero] at *
  refine ⟨hF.self_of_nhds, ?_⟩
  simpa using (hasDerivAt_id' t).mul_const (env "c" * P.pow (env "a") (env "m"))

theorem rule23_constant_fractional_real : rule23_constant.HoldsF .real :=
  scaledFlat_holdsF Interp.real PowerExt.real

theorem rule23_constant_fractional_complex : rule23_constant.HoldsF .complex :=
  scaledFlat_holdsF Interp.complex PowerExt.complex

theorem _root_.OSR.Rubi.Section1_1_1_1.PowerLaws.real : Toolkit.PowerLaws Interp.real PowerExt.real where
  pow_ne u p h := by
    change u ^ p ≠ 0
    rcases h with h | ⟨h, k, rfl⟩
    · exact (Real.rpow_pos_of_pos h p).ne'
    · rw [Real.rpow_intCast]; exact zpow_ne_zero k h
  defined_mul_int u p k h := h.elim Or.inl fun ⟨hu, j, hj⟩ =>
    Or.inr ⟨hu, j * k, by rw [hj]; push_cast; ring⟩
  pow_mul_int u p k h := by
    change u ^ (p * (k : ℝ)) = (u ^ p) ^ k
    rcases h with h | ⟨h, j, rfl⟩
    · rw [Real.rpow_mul h.le, Real.rpow_intCast]
    · rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]
  defined_add u p q h h' := by
    rcases h with h | ⟨h, j, rfl⟩
    · exact Or.inl h
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h, j + k, by push_cast; ring⟩
  pow_add u p q h h' := by
    change u ^ (p + q) = u ^ p * u ^ q
    rcases h with h | ⟨h, j, rfl⟩
    · exact Real.rpow_add h p q
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Real.rpow_add h' _ _
    · rw [Real.rpow_add_intCast h, Real.rpow_intCast, Real.rpow_intCast]
  pos_defined e q h := Or.inl h
  pos_mul_defined e u q he h := h.elim (fun h => Or.inl (mul_pos he h))
    fun ⟨hu, hk⟩ => Or.inr ⟨mul_ne_zero (ne_of_gt he) hu, hk⟩
  pos_mul_pow e u q he h := by
    change (e * u) ^ q = e ^ q * u ^ q
    rcases h with h | ⟨h, j, rfl⟩
    · exact Real.mul_rpow (le_of_lt he) h.le
    · rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

theorem _root_.OSR.Rubi.Section1_1_1_1.PowerLaws.complex : Toolkit.PowerLaws Interp.complex PowerExt.complex where
  pow_ne u p h := by
    change u ^ p ≠ 0
    have hu : u ≠ 0 := PowerCalc.complex.ne_zero u p h
    rw [Complex.cpow_def_of_ne_zero hu]; exact Complex.exp_ne_zero _
  defined_mul_int u p k h := h.elim Or.inl fun ⟨hu, j, hj⟩ =>
    Or.inr ⟨hu, j * k, by rw [hj]; push_cast; ring⟩
  pow_mul_int u p k _ := Complex.cpow_mul_int u p k
  defined_add u p q h h' := by
    rcases h with h | ⟨h, j, rfl⟩
    · exact Or.inl h
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h, j + k, by push_cast; ring⟩
  pow_add u p q h _ := Complex.cpow_add p q (PowerCalc.complex.ne_zero u p h)
  pos_defined e q h := by
    obtain ⟨r, hr, rfl⟩ := Toolkit.complex_pos h
    exact Or.inl (Complex.ofReal_mem_slitPlane.2 hr)
  pos_mul_defined e u q he h := by
    obtain ⟨r, hr, rfl⟩ := Toolkit.complex_pos he
    rcases h with h | ⟨h, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr, hr.ne'] using h
    · exact Or.inr ⟨mul_ne_zero (by exact_mod_cast hr.ne') h, hk⟩
  pos_mul_pow e u q he h := by
    obtain ⟨r, hr, rfl⟩ := Toolkit.complex_pos he
    have hu : u ≠ 0 := PowerCalc.complex.ne_zero u q h
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    change ((r : ℂ) * u) ^ q = (r : ℂ) ^ q * u ^ q
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hu), Complex.cpow_def_of_ne_zero hr',
      Complex.cpow_def_of_ne_zero hu, Complex.log_ofReal_mul hr hu, ← Complex.exp_add,
      Complex.ofReal_log hr.le, add_mul]

/-- A power of `a / x` with a non-integer exponent. -/
theorem r1111c25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule25.conditions rule25.body rule25.result := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "p" = p at *
  have hp : p + -1 ≠ 0 := by
    intro h
    exact hcs 1 (by rw [eq_neg_of_add_eq_zero_left h]; simp)
  obtain ⟨hx, hA⟩ := hF
  simp only [K.pow_neg_one] at *
  have ht : t ≠ 0 := by
    have := K.ne_zero _ _ hA.self_of_nhds
    exact fun h => this (by simp [h])
  refine ⟨⟨⟨hx, hA.mono fun v hv => K.defined_add_neg_one hv⟩, Or.inl hp⟩, ?_⟩
  have hA0 := hA.self_of_nhds
  have hu := K.ne_zero _ _ hA0
  convert ((K.hasDerivAt_comp' (f := fun v => a * v⁻¹) (K.defined_add_neg_one hA0)
    ((hasDerivAt_inv ht).const_mul a)).const_mul (-a)).mul_const ((p + -1)⁻¹) using 1
  · funext v; ring
  rw [K.pow_add_neg_one p hu]
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  field_simp

theorem rule25_fractional_real : rule25.HoldsF .real :=
  r1111c25_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule25_fractional_complex : rule25.HoldsF .complex :=
  r1111c25_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Substitution `u = x ^ n` when `(m + 1) / n` is an integer. -/
theorem r1111c27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (L : Toolkit.PowerLaws I P) :
    AntiderivSubstHoldsF I P "x" rule27.conditions rule27.body rule27.result
      rule27.integrals rule27.substs := by
  intro env hcs t hF
  have hc := hcs _ (List.mem_singleton.2 rfl)
  obtain ⟨hd, k, hk⟩ := hc
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [DefinedF, evalF] at hd hk
  simp [rule27, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hn : n ≠ 0 := hd.elim id (K.ne_zero _ _)
  obtain ⟨hM, hN, hA⟩ := hF
  have hM0 := hM.self_of_nhds; have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds
  have ht := K.ne_zero _ _ hM0
  have hu := K.ne_zero _ _ hA0
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  have hx : P.pow t n ≠ 0 := right_ne_zero_of_mul hu
  have hka : P.powDefined a ((m + 1) * n⁻¹ + -1) := by
    rw [hk, show (k : 𝕜) + -1 = ((k - 1 : ℤ) : 𝕜) by push_cast; ring]
    exact K.int_defined a _ ha
  have hkv : P.pow a ((m + 1) * n⁻¹ + -1) = a ^ (k - 1) := by
    rw [hk, show (k : 𝕜) + -1 = ((k - 1 : ℤ) : 𝕜) by push_cast; ring, K.pow_int]
  have hshift : (m + 1) * n⁻¹ + p + -1 = p + ((k - 1 : ℤ) : 𝕜) := by
    rw [hk]; push_cast; ring
  have hcont : Tendsto (fun u : 𝕜 => a * u) (𝓝 (P.pow t n)) (𝓝 (a * P.pow t n)) :=
    (continuous_const.mul continuous_id).tendsto _
  refine ⟨⟨hN, Or.inl hn, ?_⟩, fun Φ hΦ =>
    ⟨⟨⟨Or.inl hn, hka⟩, Or.inl ⟨hn, hkv ▸ zpow_ne_zero _ ha⟩⟩, ?_⟩⟩
  · rw [hshift]
    exact hcont.eventually (K.defined_nhds _ _ (K.shift_defined _ _ _ hA0))
  convert (hΦ.comp t (K.hasDerivAt_var hN0)).const_mul
    ((n * P.pow a ((m + 1) * n⁻¹ + -1))⁻¹) using 1
  · rfl
  have hm : P.pow t m * t = P.pow t n ^ k := by
    rw [← L.pow_mul_int t n k hN0, ← K.pow_add_one m ht, ← hk]
    congr 1; field_simp
  rw [hkv, hshift, K.pow_add_int _ _ _ hu, mul_zpow, zpow_sub_one₀ hx, ← hm]
  have hak := zpow_ne_zero (k - 1) ha
  field_simp

theorem rule27_fractional_real : rule27.HoldsF .real :=
  r1111c27_holdsF Interp.real PowerExt.real PowerCalc.real Section1_1_1_1.PowerLaws.real

theorem rule27_fractional_complex : rule27.HoldsF .complex :=
  r1111c27_holdsF Interp.complex PowerExt.complex PowerCalc.complex Section1_1_1_1.PowerLaws.complex

/-- A power of `x` is absorbed by the power of `a x ^ n` when `m / n` is an integer. -/
theorem r1111c28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (L : Toolkit.PowerLaws I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result
      rule28.integrals := by
  intro env hcs t hF
  have hc := hcs (.int (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1)))))
    (by simp [rule28])
  obtain ⟨hd, k, hk⟩ := hc
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [DefinedF, evalF] at hd hk
  simp [rule28, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hn : n ≠ 0 := hd.elim id (K.ne_zero _ _)
  obtain ⟨hM, hN, hA⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds
  have hu := K.ne_zero _ _ hA0
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  have hak := zpow_ne_zero k ha
  rw [hk]
  refine ⟨⟨hN, Or.inl hn, hA.mono fun v hv => K.shift_defined _ _ k hv⟩, fun Φ hΦ =>
    ⟨⟨⟨Or.inl hn, K.int_defined a k ha⟩, Or.inl (by rw [K.pow_int]; exact hak)⟩, ?_⟩⟩
  convert hΦ.const_mul ((P.pow a k)⁻¹) using 1
  have hm : P.pow t m = P.pow t n ^ k := by
    rw [← L.pow_mul_int t n k hN0, ← hk]
    congr 1; field_simp
  rw [K.pow_int, K.pow_add_int _ _ _ hu, mul_zpow, hm]
  field_simp

theorem rule28_fractional_real : rule28.HoldsF .real :=
  r1111c28_holdsF Interp.real PowerExt.real PowerCalc.real Section1_1_1_1.PowerLaws.real

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
  r1111c28_holdsF Interp.complex PowerExt.complex PowerCalc.complex Section1_1_1_1.PowerLaws.complex

/-- The common power of `x` in 2 terms moves into the power of `e x`. -/
theorem r1111c11_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (L : Toolkit.PowerLaws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result
      rule11.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (by simp [rule11])
  have hc := hcs (.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)))
    (by simp [rule11])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [CondF, DefinedF, evalF] at hc hk
  simp [rule11, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "u" = u, env "e" = e, env "m" = m, env "a" = a, env "r" = r, env "p" = p, env "b" = b, env "s" = s at *
  subst hk
  replace hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e :=
    hc.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id
  obtain ⟨hX, ⟨hR, hS0⟩, hB⟩ := hF
  obtain ⟨hD0, hE0⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (s + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v s = P.pow v r * P.pow v (s + -r) :=
    ⟨(hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).2⟩
  have hfac : ∀ᶠ v in 𝓝 t, a * P.pow v r + b * P.pow v s =
      P.pow v r * (a + b * P.pow v (s + -r)) := by
    filter_upwards [hE0] with v h0
    rw [h0]; ring
  have hI : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * P.pow v (s + -r)) (k : 𝕜) := by
    filter_upwards [hB, hfac] with v hv h
    exact K.int_defined _ k (right_ne_zero_of_mul (h ▸ K.ne_zero _ _ hv))
  obtain ⟨he, hne, -, hval⟩ := K.scaled L hX.self_of_nhds hR.self_of_nhds hc
  refine ⟨⟨(hX.and hR).mono fun v h => (K.scaled L h.1 h.2 hc).2.2.1, hD0, hI⟩,
    fun Φ hΦ => ⟨⟨he, Or.inl hne⟩, ?_⟩⟩
  simp only [K.pow_neg_one]
  convert hΦ.const_mul ((P.pow e (k * r))⁻¹) using 1
  rw [hval, hfac.self_of_nhds, K.pow_int, K.pow_int, mul_zpow]
  generalize P.pow e (k * r) = E at hne ⊢
  field_simp

theorem rule11_fractional_real : rule11.HoldsF .real :=
  r1111c11_holdsF Interp.real PowerExt.real PowerCalc.real Section1_1_1_1.PowerLaws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex :=
  r1111c11_holdsF Interp.complex PowerExt.complex PowerCalc.complex Section1_1_1_1.PowerLaws.complex

/-- The common power of `x` in 3 terms moves into the power of `e x`. -/
theorem r1111c12_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (L : Toolkit.PowerLaws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result
      rule12.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (by simp [rule12])
  have hc := hcs (.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)))
    (by simp [rule12])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [CondF, DefinedF, evalF] at hc hk
  simp [rule12, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "u" = u, env "e" = e, env "m" = m, env "a" = a, env "r" = r, env "p" = p, env "b" = b, env "s" = s, env "c" = c, env "t" = t' at *
  subst hk
  replace hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e :=
    hc.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id
  obtain ⟨hX, ⟨⟨hR, hS0⟩, hS1⟩, hB⟩ := hF
  obtain ⟨hD0, hE0⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (s + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v s = P.pow v r * P.pow v (s + -r) :=
    ⟨(hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).2⟩
  obtain ⟨hD1, hE1⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (t' + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v t' = P.pow v r * P.pow v (t' + -r) :=
    ⟨(hR.and hS1).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS1).mono fun v h => (K.lowered L h.1 h.2).2⟩
  have hfac : ∀ᶠ v in 𝓝 t, a * P.pow v r + b * P.pow v s + c * P.pow v t' =
      P.pow v r * (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r)) := by
    filter_upwards [hE0, hE1] with v h0 h1
    rw [h0, h1]; ring
  have hI : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r)) (k : 𝕜) := by
    filter_upwards [hB, hfac] with v hv h
    exact K.int_defined _ k (right_ne_zero_of_mul (h ▸ K.ne_zero _ _ hv))
  obtain ⟨he, hne, -, hval⟩ := K.scaled L hX.self_of_nhds hR.self_of_nhds hc
  refine ⟨⟨(hX.and hR).mono fun v h => (K.scaled L h.1 h.2 hc).2.2.1, ⟨hD0, hD1⟩, hI⟩,
    fun Φ hΦ => ⟨⟨he, Or.inl hne⟩, ?_⟩⟩
  simp only [K.pow_neg_one]
  convert hΦ.const_mul ((P.pow e (k * r))⁻¹) using 1
  rw [hval, hfac.self_of_nhds, K.pow_int, K.pow_int, mul_zpow]
  generalize P.pow e (k * r) = E at hne ⊢
  field_simp

theorem rule12_fractional_real : rule12.HoldsF .real :=
  r1111c12_holdsF Interp.real PowerExt.real PowerCalc.real Section1_1_1_1.PowerLaws.real

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  r1111c12_holdsF Interp.complex PowerExt.complex PowerCalc.complex Section1_1_1_1.PowerLaws.complex

/-- The common power of `x` in 4 terms moves into the power of `e x`. -/
theorem r1111c13_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (L : Toolkit.PowerLaws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result
      rule13.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (by simp [rule13])
  have hc := hcs (.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)))
    (by simp [rule13])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [CondF, DefinedF, evalF] at hc hk
  simp [rule13, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "u" = u, env "e" = e, env "m" = m, env "a" = a, env "r" = r, env "p" = p, env "b" = b, env "s" = s, env "c" = c, env "t" = t', env "d" = d, env "q" = q at *
  subst hk
  replace hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e :=
    hc.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id
  obtain ⟨hX, ⟨⟨⟨hR, hS0⟩, hS1⟩, hS2⟩, hB⟩ := hF
  obtain ⟨hD0, hE0⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (s + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v s = P.pow v r * P.pow v (s + -r) :=
    ⟨(hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).2⟩
  obtain ⟨hD1, hE1⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (t' + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v t' = P.pow v r * P.pow v (t' + -r) :=
    ⟨(hR.and hS1).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS1).mono fun v h => (K.lowered L h.1 h.2).2⟩
  obtain ⟨hD2, hE2⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (q + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v q = P.pow v r * P.pow v (q + -r) :=
    ⟨(hR.and hS2).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS2).mono fun v h => (K.lowered L h.1 h.2).2⟩
  have hfac : ∀ᶠ v in 𝓝 t, a * P.pow v r + b * P.pow v s + c * P.pow v t' + d * P.pow v q =
      P.pow v r * (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r) + d * P.pow v (q + -r)) := by
    filter_upwards [hE0, hE1, hE2] with v h0 h1 h2
    rw [h0, h1, h2]; ring
  have hI : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r) + d * P.pow v (q + -r)) (k : 𝕜) := by
    filter_upwards [hB, hfac] with v hv h
    exact K.int_defined _ k (right_ne_zero_of_mul (h ▸ K.ne_zero _ _ hv))
  obtain ⟨he, hne, -, hval⟩ := K.scaled L hX.self_of_nhds hR.self_of_nhds hc
  refine ⟨⟨(hX.and hR).mono fun v h => (K.scaled L h.1 h.2 hc).2.2.1, ⟨⟨hD0, hD1⟩, hD2⟩, hI⟩,
    fun Φ hΦ => ⟨⟨he, Or.inl hne⟩, ?_⟩⟩
  simp only [K.pow_neg_one]
  convert hΦ.const_mul ((P.pow e (k * r))⁻¹) using 1
  rw [hval, hfac.self_of_nhds, K.pow_int, K.pow_int, mul_zpow]
  generalize P.pow e (k * r) = E at hne ⊢
  field_simp

theorem rule13_fractional_real : rule13.HoldsF .real :=
  r1111c13_holdsF Interp.real PowerExt.real PowerCalc.real Section1_1_1_1.PowerLaws.real

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  r1111c13_holdsF Interp.complex PowerExt.complex PowerCalc.complex Section1_1_1_1.PowerLaws.complex

/-- Rubi 4.17.3.0 1.1.1.1 #14 with `a ≠ 0`. -/
def rule14_nonzeroConstant : CRule :=
  { rule14_nondegenerate with
    id := "integration.release4173_1_1_1_1_r14_nonzero_constant"
    conditions := rule14_nondegenerate.conditions ++ [.ne (.var "a") (.int 0)] }

theorem rule14_nonzeroConstant_real : rule14_nonzeroConstant.Holds .real := fun env hcs =>
  rule14_nondegenerate_real env fun c hc => hcs c (List.mem_append_left _ hc)

theorem rule14_nonzeroConstant_complex : rule14_nonzeroConstant.Holds .complex := fun env hcs =>
  rule14_nondegenerate_complex env fun c hc => hcs c (List.mem_append_left _ hc)

theorem r1111c14NonzeroConst_holdsF (I : Interp 𝕜) (P : PowerExt I)
    (K : PowerCalc I P) (L : Toolkit.PowerLaws I P) :
    AntiderivRecHoldsF I P "x" rule14_nonzeroConstant.conditions rule14_nonzeroConstant.body
      rule14_nonzeroConstant.result rule14_nonzeroConstant.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "m"))
    (by simp [rule14_nonzeroConstant, rule14_nondegenerate, rule14])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [rule14_nonzeroConstant, rule14_nondegenerate, rule14, CondF, DefinedF, evalF] at hcs hk
  simp [rule14_nonzeroConstant, rule14_nondegenerate, rule14, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "mm" = mm,
    env "n" = n, env "n2" = n2, env "p" = p, env "u" = u, env "v" = w at *
  subst hk
  obtain ⟨rfl, hq, -, -, hmm, -, ha⟩ := hcs
  obtain rfl : mm = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hmm
  simp only [K.pow_two] at hq
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have key : ∀ᶠ x in 𝓝 t, c ≠ 0 ∧ a + -(b * P.pow x n) ≠ 0 ∧
      P.pow (a + b * P.pow x n) ((-k : ℤ) : 𝕜) * P.pow (c + d * P.pow x (2 * n)) k =
        P.pow c k * (P.pow a (2 * k))⁻¹ * P.pow (a + -(b * P.pow x n)) k := by
    filter_upwards [hN, hA, hC] with x h1 h2 h3
    have hsq : P.pow x (2 * n) = P.pow x n ^ 2 := by
      have := L.pow_mul_int x n 2 h1
      rw [mul_comm]; exact_mod_cast this
    have h2' := K.ne_zero _ _ h2
    have h3' := K.ne_zero _ _ h3
    rw [hsq] at h3' ⊢
    rw [K.pow_int, K.pow_int, K.pow_int, K.pow_int,
      show (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) by push_cast; ring, K.pow_int]
    exact Toolkit.cancelConjugate k ha hq h2' h3'
  have h2k : P.powDefined a (2 * (k : 𝕜)) := by
    have := K.int_defined a (2 * k) ha
    rwa [Int.cast_mul, Int.cast_ofNat] at this
  have hc := key.self_of_nhds.1
  simp only [K.pow_neg_one]
  have hres : ∀ᶠ x in 𝓝 t, w * P.pow c k * (P.pow a (2 * k))⁻¹ *
      P.pow (a + -(b * P.pow x n)) k =
        w * P.pow (a + b * P.pow x n) ((-k : ℤ) : 𝕜) * P.pow (c + d * P.pow x (2 * n)) k :=
    key.mono fun x h => by linear_combination (-w) * h.2.2
  refine ⟨⟨⟨⟨K.int_defined c k hc, h2k, Or.inl (L.pow_ne _ _ h2k)⟩, hN,
    key.mono fun x h => K.int_defined _ k h.2.1⟩, ?_⟩, fun Φ hΦ => ?_⟩
  · filter_upwards [hE, hres] with x h h'
    rwa [h']
  · rwa [hres.self_of_nhds] at hΦ

theorem rule14_nonzeroConstant_fractional_real : rule14_nonzeroConstant.HoldsF .real :=
  r1111c14NonzeroConst_holdsF Interp.real PowerExt.real PowerCalc.real Section1_1_1_1.PowerLaws.real

theorem rule14_nonzeroConstant_fractional_complex : rule14_nonzeroConstant.HoldsF .complex :=
  r1111c14NonzeroConst_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    Section1_1_1_1.PowerLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule24_fractional_real : CRule.HoldsF rule24 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule24_fractional_complex : CRule.HoldsF rule24 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi.S1_1_1_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_1_1.rule14_complex : OSR.Rubi.S1_1_1_1.rule14.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_1_1.rule14_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_1_1_1.rule14, OSR.Rubi.S1_1_1_1.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h1 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_1_1.rule14_nondegenerate_complex

theorem OSR.Rubi.S1_1_1_1.rule14_fractional_complex : OSR.Rubi.S1_1_1_1.rule14.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_1.rule14_nonzeroConstant) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_1_1_1.rule14, OSR.Rubi.S1_1_1_1.rule14_nonzeroConstant, OSR.Rubi.S1_1_1_1.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h1 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_1_1.rule14_nonzeroConstant_fractional_complex

theorem OSR.Rubi.S1_1_1_1.rule14_fractional_real : OSR.Rubi.S1_1_1_1.rule14.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_1.rule14_nonzeroConstant) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_1_1_1.rule14, OSR.Rubi.S1_1_1_1.rule14_nonzeroConstant, OSR.Rubi.S1_1_1_1.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h1 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_1_1.rule14_nonzeroConstant_fractional_real

theorem OSR.Rubi.S1_1_1_1.rule14_real : OSR.Rubi.S1_1_1_1.rule14.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_1_1.rule14_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_1_1_1.rule14, OSR.Rubi.S1_1_1_1.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h1 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule14])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_1_1.rule14_nondegenerate_real

theorem OSR.Rubi.S1_1_1_1.rule23_complex : OSR.Rubi.S1_1_1_1.rule23.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_1_1.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_1.rule23, OSR.Rubi.S1_1_1_1.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_1.rule23_nondegenerate_complex

theorem OSR.Rubi.S1_1_1_1.rule23_fractional_complex : OSR.Rubi.S1_1_1_1.rule23.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_1.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_1.rule23, OSR.Rubi.S1_1_1_1.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_1.rule23_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_1.rule23_fractional_real : OSR.Rubi.S1_1_1_1.rule23.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_1.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_1.rule23, OSR.Rubi.S1_1_1_1.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_1.rule23_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_1_1.rule23_real : OSR.Rubi.S1_1_1_1.rule23.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_1_1.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_1.rule23, OSR.Rubi.S1_1_1_1.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_1.rule23_nondegenerate_real

theorem OSR.Rubi.S1_1_1_1.rule9_complex : OSR.Rubi.S1_1_1_1.rule9.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_1_1.rule9_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_1_1_1.rule9, OSR.Rubi.S1_1_1_1.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_1_1.rule9_nondegenerate_complex

theorem OSR.Rubi.S1_1_1_1.rule9_fractional_complex : OSR.Rubi.S1_1_1_1.rule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_1.rule9_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_1_1_1.rule9, OSR.Rubi.S1_1_1_1.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_1_1.rule9_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_1.rule9_fractional_real : OSR.Rubi.S1_1_1_1.rule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_1.rule9_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_1_1_1.rule9, OSR.Rubi.S1_1_1_1.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_1_1.rule9_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_1_1.rule9_real : OSR.Rubi.S1_1_1_1.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_1_1.rule9_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_1_1_1.rule9, OSR.Rubi.S1_1_1_1.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_1_1.rule9_nondegenerate_real
